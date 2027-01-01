import R5ZCantorLiftMove
/-! The local facts about a single native notation, including the exact
    image test before the proposed target is known to be a real head. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S : α → Prop} {T : β → Prop}
variable {b : Books α α} {w : List α} {x : α} {n : ℕ}

def SelfWord (A : LiftRun α) (F : Face α) (b : Books α α) (w : List α) :=
  b.high = [] ∧ ∃ d, w = [d] ∧ F.real d ∧ A.stable d = true

def SingleHead (A : LiftRun α) (F : Face α) (S : α → Prop) :=
  ∀ x, F.real x → S x ∧ A.site.tree x =
    .node x (.tail A.site.empty) (.tail A.site.empty)

structure Rules (A : LiftRun α) (F : Face α) (N : Names α) (S : α → Prop) : Prop
    extends Side A F N S, ImageOrder A F N S, RenameRaised A F N where
  single : SingleHead A F S
  declines : A.Declines F.Fin
  uses : ∀ x, F.real x → ∀ b w, A.raise x = some (b,w) → Uses F x b
  lower : ∀ x, F.real x → ∀ b w, A.raise x = some (b,w) → A.lower b w = some x
  cover : ∀ x, F.real x → ∀ b w, A.raise x = some (b,w) → A.Cover N S F.real b w
  self : ∀ x, F.real x → ∀ b w, A.raise x = some (b,w) → (A.stable x = true ↔ SelfWord A F b w)
  point : ∀ x, F.Fin x → A.stable x = true → ∃ d,
    F.dense x = some d ∧ A.raise x = some (⟨[],F.q.support x⟩,[d])

theorem Rules.inv (a : Rules A F N S) (n : ℕ) : Invariant F N (A.Level F n) :=
  a.toRenameRaised.invariant a.declines a.uses n

theorem Rules.total (a : Rules A F N S) (v : F.Fin x) : ∃ b w, A.raise x = some (b,w) := by
  cases k : A.stable x with
  | false => exact a.declines.raise _ v k
  | true => obtain ⟨_,_,e⟩ := a.point _ v k;exact ⟨_,_,e⟩

theorem Rules.piece (a : Rules A F N S) (v : A.Level F (n+1) x) (e : A.raise x = some (b,w)) :
    Piece A F N S (A.Level F n) b w := by
  refine ⟨a.cover _ v.fin.1 _ _ e,fun _ i => v.fin.2 _ ((a.uses _ v.fin.1 _ _ e _).mpr (.inl i)),?_⟩
  cases k : A.stable x with
  | false => exact v.calls k e
  | true =>
    obtain ⟨d,m,p⟩ := a.point _ v.fin k
    obtain ⟨d₁,u,i,_⟩ := R5ZHeadNatural.lower a.model v.fin
    have ed := Option.some.inj (u.symm.trans m)
    subst d₁
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans p))
    obtain ⟨_,d₂,r,j,l⟩ := (a.self _ v.fin.1 _ _ p).mp k
    have ed₂ := List.singleton_inj.mp r
    subst d₂
    intro h g
    have eq : h = d := by
      simpa [Calls,(a.single d j).2,Named.heads] using g
    exact eq.symm ▸ Level.stable i l

theorem Rules.point_info (a : Rules A F N S) (v : A.Level F 0 x) :
    ∃ d, F.dense x = some d ∧ A.raise x = some (⟨[],F.q.support x⟩,[d]) ∧ A.Level F 0 d := by
  obtain ⟨d,l,t⟩ := a.point _ v.fin (level_zero.mp v).2
  obtain ⟨_,i,h,_⟩ := R5ZHeadNatural.lower a.model v.fin
  obtain rfl := Option.some.inj (i.symm.trans l)
  obtain ⟨_,_,j,_,s⟩ := (a.self _ v.fin.1 _ _ t).mp (level_zero.mp v).2
  obtain rfl := List.singleton_inj.mp j
  exact ⟨_,l,t,level_zero.mpr ⟨h,s⟩⟩
end R5Z.Cantor.Queries.LiftRun
