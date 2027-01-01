import R5ZCantorLiftExtend
/-! Two-way induction from the complete suborders of stable heads. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}
variable {r : α → Option β} {s : β → Option α}

structure Bridge (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (S : α → Prop) (T : β → Prop) : Prop where
  left : Rules A F N S
  right : Rules D G M T
  empty : A.site.Empty D.site
  inputs : A.Prepares D F.Fin
  natural : ∀ P Q, (∀ x, P x → F.Fin x) → (∀ y, Q y → G.Fin y) →
    Invariant F N P → Invariant G M Q → ∀ f : α → Option β, ∀ g : β → Option α,
    Segment F G P Q f → Segment G F Q P g → Returns P f g →
    NaturalOn F N G M P f ∧ Returns Q g f
  pass : ∀ P Q f, Align A D F G N M S T P Q f → A.Preserves D P f →
    Pass A D F G N M S T P Q f

theorem Bridge.align (a : Bridge A D F G N M S T)
    (l : Segment F G (A.Level F n) (D.Level G n) f)
    (h : Segment G F (D.Level G n) (A.Level F n) g) (k : Returns (A.Level F n) f g) :
    Align A D F G N M S T (A.Level F n) (D.Level G n) f ∧ Returns (D.Level G n) g f := by
  have i : ∀ x, A.Level F n x → F.Fin x := fun _ u => u.fin
  have j : ∀ y, D.Level G n y → G.Fin y := fun _ u => u.fin
  have u := a.left.inv n
  obtain ⟨b,e⟩ := a.natural _ _ i j u (a.right.inv n) f g l h k
  exact ⟨⟨a.left.toSide,a.right.toSide,a.empty,i,j,u,l,b⟩,e⟩

theorem Bridge.base (a : Bridge A D F G N M S T)
    (l : Segment F G (A.Level F 0) (D.Level G 0) f)
    (h : Segment G F (D.Level G 0) (A.Level F 0) g) (k : Returns (A.Level F 0) f g) :
    Prior A D F G 0 f g ∧ Returns (D.Level G 0) g f := by
  obtain ⟨z,b⟩ := a.align l h k
  refine ⟨⟨l,k,?_,stable_square a.left a.right z⟩,b⟩
  intro x i y e
  exact (level_zero.mp i).2.trans (level_zero.mp (l.result i e).1).2.symm

theorem Bridge.extend (a : Bridge A D F G N M S T)
    (l : Prior A D F G n (A.head D r) (D.head A s))
    (h : Prior D A G F n (D.head A s) (A.head D r)) :
    Prior A D F G (n+1) (A.head D r) (D.head A s) :=
  next_level a.left a.right a.inputs (a.pass _ _ _ (a.align l.seg h.seg l.ret).1 l.st) l

theorem Bridge.all (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
    (l : Segment F G (A.Level F 0) (D.Level G 0) (A.head D r))
    (h : Segment G F (D.Level G 0) (A.Level F 0) (D.head A s))
    (k : Returns (A.Level F 0) (A.head D r) (D.head A s)) (n : ℕ) :
    Prior A D F G n (A.head D r) (D.head A s) ∧ Prior D A G F n (D.head A s) (A.head D r) := by
  induction n with
  | zero =>
    obtain ⟨p,t⟩ := a.base l h k
    exact ⟨p,(d.base h l t).1⟩
  | succ _ ih => exact ⟨a.extend ih.1 ih.2,d.extend ih.2 ih.1⟩
end R5Z.Cantor.Queries.LiftRun
