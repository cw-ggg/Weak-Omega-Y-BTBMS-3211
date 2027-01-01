import R5ZCheckDrops

/-!
`M[d][n]` 上实际使用的逆质量矩阵。把 `advanceWeight` 的严格下三角
六个分量逐行展开。对任意档次证明闭式及两组三元组和尾项等式。
-/
set_option maxHeartbeats 1000000
namespace R5ZCheck.Matrix
open R5ZCheck.Drops

structure Lower where
  x : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ

def identity : Lower := ⟨0,0,0,0,0,0⟩

def advance (p : Lower) : Lower :=
  let x := p.x+1
  let b := p.b+x
  let a := p.a+b
  let f := p.f+b
  let e := p.e+p.f*x+a
  ⟨x,a,b,p.c+e,e,f⟩

def steps (k : ℕ) : Lower := Nat.rec (motive := fun _ => Lower) identity (fun _ p => advance p) k

def mat (t : ℕ) := steps (t+1)

theorem next (t : ℕ) : mat (t+1) = advance (mat t) := rfl

def sec (r : ℕ) := 4+6*r+4*r.choose 2+r.choose 3
def diag (r : ℕ) := 3+3*r+r.choose 2
def bottom (r : ℕ) := coeff r 8 29 60 75 56 23 4
def middle (r : ℕ) := coeff r 7 22 38 37 19 4 0

def explicit (r : ℕ) : Lower := ⟨r+2,sec r,diag r,bottom r,middle r,sec r⟩

theorem times_choose (r k : ℕ) :
    r * r.choose k = k * r.choose k + (k+1) * r.choose (k+1) := by
  have h := Nat.add_one_mul_choose_eq r k
  rw [Nat.choose_succ_succ',Nat.add_mul,Nat.mul_add _ k 1,Nat.mul_one,
    Nat.one_mul,Nat.add_mul] at h
  rw [Nat.mul_comm k,Nat.mul_comm (k+1),Nat.mul_add _ k 1,Nat.mul_one]
  omega

theorem prod_sec (r : ℕ) :
    sec r * (r+2+1) = 12+28*r+32*r.choose 2+18*r.choose 3+4*r.choose 4 := by
  have m1 := times_choose r 1
  rw [Nat.choose_one_right] at m1
  have m2 := times_choose r 2
  have m3 := times_choose r 3
  simp only [Nat.reduceAdd] at m1 m2 m3
  rw [Nat.mul_comm,sec,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_add,Nat.one_mul,Nat.mul_left_comm r 6,Nat.mul_left_comm r 4]
  omega

theorem closed (r : ℕ) : mat (r+1) = explicit r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [next,ih]
    simp only [advance,explicit,prod_sec]
    congr 1 <;> simp only [sec,diag,bottom,middle,coeff,Nat.choose_succ_succ',Nat.choose_one_right,Nat.reduceAdd] <;> omega

theorem crown_eq (r : ℕ) : crown (r+1) = 1+sec r+diag r := by
  unfold crown
  rw [Nat.add_assoc 1 (sec r) (diag r)]
  congr 1
  apply Nat.div_eq_of_eq_mul_right (by decide)
  have m1 := times_choose r 1
  have m2 := times_choose r 2
  simp only [Nat.reduceAdd,Nat.choose_one_right] at m1 m2
  have m3 : r * (r*r) = r + 6*r.choose 2 + 6*r.choose 3 := by
    rw [m1,Nat.mul_add,Nat.one_mul,Nat.mul_left_comm r 2];omega
  have eq : (r+1+1)*(r+1+2)*(r+1+6) = r*(r*r)+12*(r*r)+41*r+42 := by grind
  rw [eq,sec,diag];omega

theorem third (r : ℕ) : (mat (r+1)).a+(mat (r+1)).b+1 = G r := by
  rw [closed,G,crown_eq];simp only [explicit];omega

theorem fourth (r : ℕ) :
    let w := mat (r+1)
    w.c+w.e+w.f+1 = Q r ∧ w.c+w.e+w.f*(r+4)+H r = P r := by
  rw [closed]
  have f := prod_sec r
  have h : sec r * (r+4) = sec r * (r+2+1) + sec r := by rw [← Nat.mul_succ]
  simp only [explicit,h,H,crown_eq]
  simp only [middle,bottom,sec,diag,P,Q,coeff,Nat.choose_succ_succ',Nat.choose_one_right,Nat.reduceAdd] at *
  constructor <;> omega

/-- 首个 `P₀` 是部分和。`act₂` 至 `act₄` 分别取当前向量的各行，首位恒为 1。 -/
def act₂ (w : Lower) (b : ℕ) := w.x+b
def act₃ (w : Lower) (b c : ℕ) := w.a+w.b*b+c
def act₄ (w : Lower) (b c d : ℕ) := w.c+w.e*b+w.f*c+d

structure Three where
  x : ℕ
  y : ℕ
  z : ℕ

def triple (x y t m : ℕ) : Three := ⟨x,y,2*y-x-(t-1)*m⟩

def left (r : ℕ) : Three :=
  let t := r+2
  let v := mat t
  let x := 1+1+act₂ v 1
  triple x (x+act₃ v 1 1) t 2

def anchor (r : ℕ) := 1+1+act₂ (mat (r+1)) 1

def right (r : ℕ) : Three :=
  let t := r+2
  let v := mat t
  let w := mat (r+1)
  let x := 1+1+act₂ w 1+act₃ w 1 (act₂ v 1)
  triple x (x+act₄ w 1 (act₂ v 1) (act₃ v 1 1)) t 2

def last (r : ℕ) : Three :=
  let w := mat (r+1)
  let x := 1+1+act₂ w 1+act₃ w 1 1
  triple x (x+act₄ w 1 1 1) (r+1) 3

theorem row₂ (r : ℕ) : act₂ (mat (r+1)) 1 = r+3 := by rw [act₂,closed];rfl

theorem row₃ (r : ℕ) : act₃ (mat (r+1)) 1 1 = G r := by simp [act₃,third]

theorem first_block (r : ℕ) : left r = ⟨M r,M r+H r,V r⟩ := by
  simp only [left,triple,row₂ (r+1),row₃ (r+1),M,V]
  change Three.mk _ (_ + H r) _ = _
  have eq : G (r+1) = H r := rfl
  rw [eq]
  congr 1 <;> omega

theorem anchor_val (r : ℕ) : anchor r = r+5 := by rw [anchor,row₂];omega

theorem second_block (r : ℕ) : right r = ⟨A r,A r+P r,C r⟩ := by
  have x : act₃ (mat (r+1)) 1 (r+4) = G r + (r+3) := by
    rw [act₃,Nat.mul_one,← third];omega
  have y : act₄ (mat (r+1)) 1 (r+4) (G (r+1)) = P r := by
    rw [act₄,Nat.mul_one]; exact (fourth r).2
  simp only [right,triple,row₂ (r+1),row₂ r,row₃ (r+1)]
  rw [x,y]
  unfold C A
  congr 1 <;> omega

theorem final_block (r : ℕ) :
    last r = ⟨r+5+G r,r+5+G r+Q r,r+5+G r+2*Q r-3*r⟩ := by
  have h : act₄ (mat (r+1)) 1 1 1 = Q r := by
    rw [act₄,Nat.mul_one,Nat.mul_one]; exact (fourth r).1
  simp only [last,triple,row₂ r,row₃ r,h]
  congr 1 <;> omega

def render (r s : ℕ) : List ℕ :=
  let f := left r
  let g := right r
  let t := last r
  let a := anchor r
  let i := f.z - 2
  let j := g.z - a
  let u := (s+1)*j
  [1,r+4,H r,H r+1,2] ++
    (series f.x f.y f.z i (s+1) 0 ++
    (((s+1)*i+4) :: a ::
    (series g.x g.y g.z j (s+1) 0 ++
    [u+t.x,u+t.y,u+t.z,u+(t.z-a)+t.x+1])))

theorem render_eq (r s : ℕ) : render r s = word r s := by
  have h : 2*(r+2)+3 ≤ H r := crown_ge _
  have p : 2*(r+1) ≤ P r := by unfold P coeff;omega
  have q : 3*r ≤ Q r := by unfold Q coeff;omega
  have a : r+5 ≤ A r := by unfold A;omega
  have m : M r = r+6 := rfl
  have v : V r = M r + 2*H r - 2*(r+1) := rfl
  have w : W r = V r - 2 := rfl
  have c : C r = A r + 2*P r - 2*(r+1) := rfl
  have j : S r = C r - (r+5) := rfl
  have l : U r s = C r + s*S r + G r := rfl
  simp only [render,first_block,second_block,final_block,anchor_val,← w,← j,word,
    List.append_cancel_left_eq,List.cons.injEq,true_and,Nat.succ_mul s]
  refine ⟨?_,?_,?_,?_,?_,trivial⟩ <;> omega

theorem inverse (r s : ℕ) :
    scan (render r s) 0 0 = [(4,2),(3*s+9,r+5)] ∧
    toB (render r s) = some (Shortcut.compact (plan r s)) ∧
    toY (Shortcut.compact (plan r s)) = some (render r s) := by
  rw [render_eq];exact ⟨marks r s,Drops.inverse r s⟩

end R5ZCheck.Matrix
