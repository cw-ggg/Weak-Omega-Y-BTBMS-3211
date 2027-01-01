import R5ZHZYRawCompile
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint
open R5HighFuse (Tables Vec)
noncomputable section
variable {U X Y I : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n m r : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {a b : X → Old V}
  {w : Y → Vec V m} {π : Y → X} {P Q : X → Prop}

theorem value (v : Var s a) : Value H s T a := .ofRep (varRead v)

theorem liftVal (v : Value H s T a) (l : Copy s w π) : Value H w (T ∘ π) (a ∘ π) :=
  v.sub ((l.up id).old (.here _))

def ctx (s : X → Vec V n) := {f : X → U | ∃ a : X → Old V, Var s a ∧ ∀ x, f x = (a x).val}

theorem term (v : Var s a) : Local.Term H (ctx s) (Local.old ∘ a) := .inl ⟨a,v,fun _ => rfl⟩

theorem simple (p : Local.Def H (ctx s) P) : Free H s T P := by
  apply compile p id
  rintro _ ⟨a,v,h⟩
  exact ⟨a,value v,h⟩

namespace Free
theorem all {D : X → Old V → Prop} (p : Free H (push s) (T ∘ Prod.fst) (fun u => D u.1 u.2)) :
    Free H s T (fun t => ∀ i, D t i) :=
  (ex (D:=fun u i => ¬D u i) p.neg).neg.congr fun _ => by simp

theorem any [Fintype I] {D : I → X → Prop} (x : Var s a)
    (p : ∀ i, Free H s T (D i)) : Free H s T (fun u => ∃ i, D i u) := by
  classical
  have f (w : Finset I) : Free H s T (fun u => ∃ i ∈ w, D i u) := by
    induction w using Finset.induction_on with
    | empty => exact ofRep ((Rep.eq x x).neg.congr fun _ => by simp)
    | insert i w _ ih => exact ((p i).or ih).congr fun _ => by simp
  simpa using f Finset.univ

/-- 子域项只在守卫为真时解释。 -/
theorem guard (p : Free H s T P)
    (q : Free H (s ∘ (Subtype.val : Subtype P → X)) (T ∘ Subtype.val) (Q ∘ Subtype.val)) :
    Free H s T (fun t => P t ∧ Q t) := by
  obtain ⟨z,h⟩ := p
  obtain ⟨u,k⟩ := q
  refine ⟨NameCode.pair H z u,?_⟩
  intro Y m π w l a
  let Y' := {y // P (π y)}
  let v : Y' → Subtype P := fun y => ⟨π y.val,y.property⟩
  have c : Copy (s ∘ (Subtype.val : Subtype P → X)) (w ∘ Subtype.val) v := by
    intro i
    obtain ⟨j,e⟩ := l i
    exact ⟨j,fun y => e y.val⟩
  obtain ⟨f,e⟩ := k v c (pull (split a).2 (π:=Subtype.val) (w:=w ∘ Subtype.val) (fun i => ⟨i,fun _ => rfl⟩))
  obtain ⟨g,b⟩ := h π l (split a).1
  refine ⟨.and g f,fun y => (and_congr (b y) Iff.rfl).trans (and_congr_right fun d => e ⟨y,d⟩)⟩

theorem byCases (p : Free H s T P)
    (q : Free H (s ∘ (Subtype.val : Subtype P → X)) (T ∘ Subtype.val) (Q ∘ Subtype.val))
    (r : Free H (s ∘ (Subtype.val : {x // ¬ P x} → X)) (T ∘ Subtype.val) (Q ∘ Subtype.val)) :
    Free H s T Q := ((p.guard q).or (p.neg.guard r)).congr fun _ => by tauto
end Free
end
end R5ZHZYRaw
