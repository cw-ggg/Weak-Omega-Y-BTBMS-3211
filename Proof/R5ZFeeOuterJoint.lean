import R5ZFeeOuterHead
import R5ZFeeOuterStep
/-! §11.5. 在未压缩保留区上组合 (11.5)、(11.6)，接入双向初段的 Trial。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open Joint
variable {α : Type} {s t : Expr} {v w : Word} {D : Side Word} {P : Word → Prop}

def Head (s : Expr) (v : Word) := s.val = 1::2::4::v

theorem check {d : ℕ} (a : Head s v) (b : Head t w) (r : Retained s t 2 d)
    (u : 0 < d) (z : (code s).Return 2 (2+d)) :
    (∀ j, ¬ (code s).Over 2 d j) ↔ w < v := by
  rw [r.compare u z,a,b]
  simp

/-- 待核准的是位置 2 的全部原生返回。内部返回已过，最大落点从旧配对初段取材料，
或由空实头给出。 -/
structure Inputs (D : Side Word) (P : Word → Prop) (s : Expr) (v : Word) : Prop where
  word : Head s v
  shape : Candidate v
  inside : Failure.Local (code s) 3
  entry : ∀ d, 2+d < (code s).n → OY.LastReturn (code s) 2 (2+d) →
    ∃ t w, Head t w ∧ Retained s t 2 d ∧ (Inner D P w ∨ w = [])

theorem Inputs.bound (i : Inputs D P s v) (h : ∀ w, Inner D P w ∨ w = [] → w < v) :
    Failure.Local (code s) 2 := by
  apply (boundary (p:=2) (code_order _) i.inside).mpr
  intro d y r
  obtain ⟨t,w,a,b,k⟩ := i.entry d y r
  have e := r.earlier
  have u : 0 < d := by omega
  exact (anchor (code_order _) r.eq.symm u y).mp ((check i.word a b u r.eq.symm).mpr (h _ k))

theorem Inputs.trial (i : Inputs D P s v) (c : Calls α D P v)
    (legal : Failure.Local (code s) 2 → D.legal v) : Trial D P v := by
  apply Y.trial i.shape c (fun w => Inner D P w ∨ w = [])
  · rintro w (b|rfl)
    · exact .inl b
    exact .inr (lt_of_le_of_ne (le_of_not_gt (List.not_lt_nil _)) (Ne.symm i.shape.1))
  exact fun h => legal (i.bound h)

theorem Inputs.local_root (i : Inputs D P s v) (c : Calls α D P v)
    (less : ∀ w, P w → w < v) : Failure.Local (code s) 2 := by
  apply i.bound
  rintro w (g|rfl)
  · suffices ∀ n f, D.cost f < n → Inner D P f → f < v from this _ _ (Nat.lt_succ_self _) g
    intro n
    induction n with
    | zero => intro f l;omega
    | succ n ih =>
      intro f l m
      by_contra bad
      obtain ⟨B,z,rest,h,o,q⟩ := c f m (fun old => bad (less f old))
      obtain ⟨w,b,k⟩ := lift_ge h i.shape o (le_of_not_gt bad) rest
      obtain ⟨s,t⟩ := q w b
      exact k.not_gt (ih w (by omega) s)
  exact lt_of_le_of_ne (le_of_not_gt (List.not_lt_nil _)) (Ne.symm i.shape.1)

end R5Z.Outer.Y
