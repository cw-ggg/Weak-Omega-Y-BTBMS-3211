import R5ZFeeRelativeAnchor
/-! 完整标准 ε 输入的首停点与逆搬。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Fee.Pieces.Forest.Relative.Cert
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5ZChain (Law pieces pieces_iff fee)
noncomputable section
variable {A : Table} {G : Grid} {n i x j d r : ℕ} {h g H : Addr}



def strongDigits := [1,2,7,13,4,11,19,31,62,93,102]
def rawDigits := [1,5,6,2,7,13,4,11,19,31,62,93,102]

theorem stopped {w : Expr} (a : w.val = strongDigits) : Letter.Halt w 4 := by
  obtain ⟨s,u,v⟩ := small_grid true
  have z : (code s).Same (code w) 4 :=
    code_front (show s.val = [1,2,7,13] ++ [] from u)
      (show w.val = [1,2,7,13] ++ [4,11,19,31,62,93,102] from a)
  have l : len w = 11 := by rw [len,a];rfl
  have t : w.val[4]'(by change 4 < len w;omega) ≤ 4 := by simp [a,strongDigits]
  refine ⟨by decide,.inr ⟨by omega,.inl t⟩,?_⟩
  intro j b h y
  obtain ⟨_,g|⟨p,k,r⟩⟩ := y.resolve_left (by omega)
  · have f : j = 2 ∨ j = 3 := by omega
    rcases f with rfl|rfl <;> simp [a,strongDigits] at g
  have q : p < j := k.path.lt
  have t : (code w) secondRow (j-1) j := by
    apply (z h).mp
    rw [v,bit];rcases (by omega : j = 2 ∨ j = 3) with rfl|rfl <;> decide +kernel
  have e : p = j-1 := by
    have y : j-1 ≤ p := le_of_not_gt fun l => k.last l ⟨_,t⟩
    omega
  rw [e] at r
  exact first_lt.not_ge (r.2 _ t)

theorem segment {w : Expr} (a : w.val = strongDigits) :
    ∃ t : Expr, t.val = [1,5,6] ∧ Letter.Segment w 4 t := by
  obtain ⟨s,u,v⟩ := small_grid true
  obtain ⟨t,b,c⟩ := small_grid false
  have y : OmegaY.Expansion.Dynamics.take w 4 = s := by
    apply Subtype.ext;change w.val.take 4 = s.val;rw [a,u];rfl
  refine ⟨t,b,?_⟩
  rw [Letter.Segment,if_neg (by decide),y]
  refine ⟨by rw [len,b];rfl,by rw [len,u];rfl,?_⟩
  intro i j o f l h
  have e : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Letter.slot_unique h (lookup (h:=single 1 3) v (by decide +kernel) (by decide +kernel))]
    exact lookup (h:=single 0 3) c (by decide +kernel) (by decide +kernel)
  all_goals
    rw [Letter.slot_unique h (lookup (h:=secondRow) v (by decide +kernel) (by decide +kernel))]
    exact lookup (h:=ground) c (by decide +kernel) (by decide +kernel)

theorem input : ∃ s : Expr, s.val = rawDigits ∧ Letter.Epsilon s ∧ Letter.Entry s [head true] ∧
    LetterRun.entry rawDigits = [head true] ∧ YRestore.restoreY [head true] = rawDigits := by
  obtain ⟨s,⟨k,m⟩,_⟩ := Letter.entry_image.mp singleton
  suffices h : s.val = rawDigits by
    exact ⟨s,h,k,m,by rw [←h];exact (LetterRun.graph k).mpr m,(YRestore.restore_entry k m).trans h⟩
  have r := YRestore.join_entry k m
  obtain ⟨w,b,_⟩ := m
  rw [StrongRun.strong_eq k ((Letter.direct_strong k).mp b)] at r
  have a : w.val = strongDigits := r.symm.trans strong_value
  have y := ((Letter.loop_inverse k).mp b).2.2
  have z : len w = 11 := by rw [len,a];rfl
  rw [Letter.Loop,if_neg (by omega)] at y
  obtain ⟨n,u,h,p,g⟩ := y
  obtain rfl := (stopped a).unique h
  obtain ⟨t,f,v⟩ := segment a
  obtain rfl := v.unique p
  rcases g.resolve_left (by omega) with ⟨_,_,j⟩ | ⟨_,d,_⟩
  · rw [j,f,a];rfl
  simp [a,strongDigits] at d
end
end R5Z.Fee.Pieces.Forest.Relative.Cert
