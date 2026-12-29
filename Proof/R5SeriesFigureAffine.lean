import R5SeriesFigureRepeat

/-! 直接复制弱侧数字，通过末数确定偏移。 -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace R5Series.Figure.Affine
variable {j n i : ℕ} {p : Data}

def step (j : ℕ) (s t : List ℕ) :=
  s.take (j+2) ++ (t.drop 2).map (fun a => a + num s (j+2) - 3)

def build (j : ℕ) (s : List ℕ) : ℕ → List ℕ :=
  Nat.rec (motive:=fun _ => List ℕ) (s.take (j+2)) (fun _ t => step j s t)

theorem shifted (l : Last j p) (n : ℕ) (h : i+2 < (next p n).1.length) :
    num (next p (n+1)).1 (j+2+i) = num (next p n).1 (2+i) + num p.1 (j+2) - 3 := by
  have a := parent_copy l n (show 2 ≤ 2+i by omega) (by omega)
  rw [show 2+i-2+(j+2)=j+2+i by omega,two l] at a
  rw [shifted_root l n];omega

theorem step_eq (l : Last j p) (n : ℕ) : step j p.1 (next p n).1 = (next p (n+1)).1 := by
  have u := size l n
  have h := size l (n+1)
  rw [Nat.succ_mul (n+1)] at h
  obtain ⟨_,r⟩ := l.path
  have w : (p.1.take (j+2)).length = j+2 := by rw [List.length_take,r.good.len,l.len];omega
  have len : (step j p.1 (next p n).1).length = (next p (n+1)).1.length := by
    rw [step,List.length_append,List.length_map,List.length_drop,w];omega
  apply List.ext_getElem len
  intro i b c
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem b,← List.getElem?_eq_getElem c,step]
  rcases lt_or_ge i (j+2) with a|a
  · rw [List.getElem?_append_left (by omega),← header l (n+1),List.getElem?_take_of_lt a]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [List.getElem?_append_right (by omega),w,Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_drop]
  have z := shifted (i:=k) l n (by omega)
  have d : 2+k < (next p n).1.length := by omega
  rw [num,num,List.getElem?_eq_getElem c,List.getElem?_eq_getElem d] at z
  rw [List.getElem?_eq_getElem c,List.getElem?_eq_getElem d,Option.map_some]
  exact congrArg some z.symm

theorem build_eq (l : Last j p) (n : ℕ) : build j p.1 n = (next p n).1 := by
  induction n with
  | zero => rw [l.zero];rfl
  | succ n ih =>
    change step j p.1 (build j p.1 n) = _
    rw [ih,step_eq l]

end R5Series.Figure.Affine
