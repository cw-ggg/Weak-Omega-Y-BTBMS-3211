import R5ZFeeOuterPrice
/-! §11.4. 保留候选使用的旧名，按首字母迭代。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y
open Joint
variable {α : Type} {v f u : Word} {r : Option Word}

/-- `none` 表示升层开头即终止于底号。每次升层允许扩大旧表。 -/
inductive Route (α : Type) (v : Word) : Word → Option Word → Prop where
  | stop (f : Word) : Route α v f (some f)
  | bottom {f u : Word} {rest : List Word} {B : Book α} :
      Change B initial f u → old B initial v → first u rest = none → Route α v f none
  | next {f u w : Word} {rest : List Word} {B : Book α} {r : Option Word} :
      Change B initial f u → old B initial v → first u rest = some w → Route α v w r →
      Route α v f r

theorem Route.upper (s : Candidate v) (k : Route α v f r) (b : v ≤ f) :
    ∃ w, r = some w ∧ v ≤ w := by
  induction k with
  | stop => exact ⟨_,rfl,b⟩
  | @bottom _ _ rest _ e o y =>
    obtain ⟨_,a,_⟩ := lift_ge e s o b rest
    rw [y] at a; contradiction
  | @next _ _ w rest _ _ e o y _ ih =>
    obtain ⟨_,a,h⟩ := lift_ge e s o b rest
    obtain rfl := Option.some.inj (y.symm.trans a)
    exact ih h

/-- (11.6)，包括底号。无需候选标准或可升层。 -/
theorem provisional (s : Candidate v) (k : Route α v f r)
    (l : ∀ w, r = some w → w < v) : f < v := by
  by_contra h
  obtain ⟨w,e,b⟩ := k.upper s (le_of_not_gt h)
  exact b.not_gt (l w e)

/-- 将 `Trial.step` 降到首片的计价、调用域保持和预算。无需提供比较方向或非空性。 -/
def Calls (α : Type) (D : Side Word) (P : Word → Prop) (v : Word) :=
  ∀ f, Inner D P f → ¬ P f → ∃ (B : Book α) (u : Word) (rest : List Word),
    Change B initial f u ∧ old B initial v ∧ ∀ w, first u rest = some w →
      Inner D P w ∧ D.cost w < D.cost f

variable {D : Side Word} {P : Word → Prop}

theorem trial (s : Candidate v) (a : Calls α D P v)
    (need : Word → Prop) (src : ∀ w, need w → Inner D P w ∨ w < v)
    (finish : (∀ w, need w → w < v) → D.legal v) : Trial D P v where
  step := by
    intro f k n b
    obtain ⟨B,u,rest,e,o,g⟩ := a f k n
    obtain ⟨w,y,l⟩ := lift_ge e s o (le_of_not_gt b) rest
    exact ⟨w,(g _ y).1,(g _ y).2,l.not_gt⟩
  checks := ⟨need,src,finish⟩

end R5Z.Outer.Y
