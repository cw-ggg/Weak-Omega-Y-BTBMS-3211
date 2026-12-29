import R5TriStartSpec
import YNext.LongShape
import YNext.Quiet

namespace R5TriStart.Tiles
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.Tiles IBLP.Shift.Tiles.Mode YNext YNext.Band
open YNext.Inside.LongTiles (formula)
noncomputable section
variable {d n i : ℕ}

def whole (d n : ℕ) := root2 ++ (wide d).fitted 2 3 [] n
def b (d n : ℕ) := (whole d n).length+1
def a (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 => b d n + 1 + 2*n
def L (d : ℕ) : ℕ → List ℕ := Nat.rec [] (fun n v => v ++ [a d n, b d n])

theorem L_step (d n : ℕ) : L d (n+1) = L d n ++ [a d n, b d n] := rfl

def floor (d n : ℕ) := whole d n ++ family (b d n) (quad 0 1 (a d n) (b d n)) (L d n)
def left (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pathAt 1 (L d n) (a d n) i
def right (d n : ℕ) : ℕ → ℕ
  | 0 => a d n
  | i+1 => b d n+i

theorem len (d n : ℕ) : (L d n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L_step,List.length_append,ih]; simp; omega

theorem more (d n t : ℕ) : whole d (n+t) = whole d n ++ (wide d).fitted (a d n) (b d n) (L d n) t := by
  induction n generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    have e := ih 1
    rw [Mode.fitted,Mode.fitted,List.append_nil] at e
    have v : b d (n+1) = b d n + (wide d).width + (L d n).length := by
      unfold b
      rw [e,List.length_append,Mode.done_len]; omega
    rw [show n.succ+t=n+(t+1) by omega,ih (t+1),Mode.fitted,←List.append_assoc,←e,v,a,L_step]
    rw [←len d n]
    rfl

theorem step (d n : ℕ) : whole d (n+1) = floor d n ++
    (three (a d n) (b d n) (a d (n+1)) :: twigs (a d n) (b d n) (a d (n+1)) d) := by
  rw [more d n 1,Mode.fitted,Mode.fitted,List.append_nil,Mode.done,←List.append_assoc,len,a]
  rfl

theorem floor_len (d n : ℕ) : (floor d n).length+1 = a d (n+1) := by
  rw [floor,List.length_append,fam_len,len,a,b]; omega

theorem after (d n : ℕ) : b d (n+1) = a d (n+1)+d+1 := by
  rw [b,step,List.length_append,List.length_cons,twigs_len]; have := floor_len d n; omega

theorem prefix_floor (d n : ℕ) : whole d n <+: floor d n := List.prefix_append _ _
theorem prefix_next (d n : ℕ) : floor d n <+: whole d (n+1) := by
  rw [step]; exact List.prefix_append _ _
theorem earlier (d : ℕ) (h : i ≤ n) : whole d i <+: whole d n := by
  rw [←Nat.add_sub_of_le h,more]; exact List.prefix_append _ _

theorem road (d n : ℕ) : Road (whole d n) 1 (L d n) (a d n) := by
  induction n with
  | zero => exact .last ⟨by change 1<2; decide,le_rfl,rfl⟩
  | succ n ih =>
    have h := Mode.fit_road (w:=wide d) ih (show (whole d n).length+1=b d n from rfl)
    rw [more d n 1,Mode.fitted,Mode.fitted,List.append_nil,L_step,a,←len d n]
    exact h

theorem data (d n : ℕ) : FamilyData (quad 0 1 (a d n) (b d n)) (b d n) (L d n) :=
  (road d n).data (by decide) (Nat.lt_succ_of_le (road d n).ends.2)

theorem top (d n : ℕ) : left d n (2*n+2) = a d n := by rw [←len d n,left,pathEnd]

theorem front (d n : ℕ) : Track (whole d n) (left d n) (2*n+2) := by
  constructor
  intro i h
  cases i with
  | zero => exact (Qedge.lift (X:=root2) (a:=0) (b:=1) ⟨by decide,by decide,rfl⟩ (earlier d (Nat.zero_le n)))
  | succ i => exact (road d n).each (i:=i) (by rw [len];omega)

theorem preserve (h : i ≤ 2*n+2) : left d (n+1) i = left d n i := by
  rcases h.eq_or_lt with rfl|l
  · rw [top,←len d n,left,L_step,pathRight 1 _ _ 0,pathZero]
  cases i with
  | zero => rfl
  | succ i => rw [left,left,L_step,pathLeft (by rw [len];omega)]

theorem stable (u : i≤2*n+2) {m : ℕ} (h : n≤m) : left d m i = left d n i := by
  induction h with
  | refl => rfl
  | @step j q ih => rw [preserve (u.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 q) 2)),ih]

theorem even {m : ℕ} (h : n≤m) : left d m (2*n+2) = a d n := (stable le_rfl h).trans (top d n)

theorem odd {m : ℕ} (h : n<m) : left d m (2*n+3) = b d n := by
  rw [stable (by omega) (show n+1≤m from h),←len d n,left,L_step,pathRight 1 _ _ 1]; rfl

theorem record (h : i≤2*n) : line (floor d n) (right d n (i+1)) =
    native (b d n) (quad 0 1 (a d n) (b d n)) (L d n) i :=
  fam_line (whole d n) (n:=b d n) rfl _ (by rw [len]; exact h)

theorem side (d n : ℕ) : Track (floor d n) (right d n) (2*n+1) := by
  constructor
  intro i l
  cases i with
  | zero => exact (road d n).entry (c:=0) (by decide) (n:=b d n) rfl
  | succ i =>
    have h := (data d n).parent (i:=i) (by rw [len];omega)
    refine ⟨by rw [right,right];omega,?_,by rw [record (by omega),h,right]⟩
    rw [right,floor,List.length_append,fam_len,len,b];omega

theorem vertical (d : ℕ) (h : i ≤ 2*n) : Vertical (floor d n) (left d n) (right d n) (i+1) := by
  have w := data d n
  have l : i ≤ (L d n).length := by rw [len];exact h
  unfold Vertical
  rw [record h]
  refine ⟨?_,w.minAt l,w.pivotAt l,w.centerAt l,?_⟩
  · rw [(w.parts l).1];have := w.size;omega
  intro j u
  rw [w.cells l]
  cases j with
  | zero => exact .inl ⟨0,by change 1<2;decide,rfl,rfl,rfl⟩
  | succ j => exact .inr ⟨j,by omega,rfl,rfl,rfl⟩

theorem terminal (d n : ℕ) : right d n (2*n+1) = (floor d n).length := by
  rw [right,floor,List.length_append,fam_len,len,b];omega

theorem raw (d : ℕ) : whole d 8 = op (F (d+1)) 8 := formula d 6

#print axioms vertical
#print axioms raw
end
end R5TriStart.Tiles
