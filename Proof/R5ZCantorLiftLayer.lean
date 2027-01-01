import R5ZCantorLiftCover
/-! An induction by promotion depth, with the entire stable suborder
    available at depth zero. No restriction on the ordinal rank. -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books)
variable {α β : Type}

def Level (A : LiftRun α) (F : Face α) : ℕ → α → Prop :=
  Nat.rec (motive:=fun _ => α → Prop) (fun x => F.Fin x ∧ A.stable x = true)
    fun _ prior x => F.Fin x ∧ (A.stable x = true ∨
      ∃ b w, A.raise x = some (b,w) ∧ ∀ h, A.Calls b w h → prior h)

def Invariant (F : Face α) (N : Names α) (P : α → Prop) :=
  ∀ x, P x → ∀ k, On N N k (F.q.support x) → ∀ y, F.rename k x = some y → F.Fin y → P y

structure RenameRaised (A : LiftRun α) (F : Face α) (N : Names α) : Prop where
  stable : ∀ x, F.Fin x → ∀ k, On N N k (F.q.support x) → ∀ y, F.rename k x = some y →
    A.stable x = A.stable y
  run : ∀ x, F.Fin x → ∀ k, On N N k (F.q.support x) → ∀ y, F.rename k x = some y →
    ∀ b w, A.raise x = some (b,w) → ∃ c, A.raise y = some (c,w) ∧
      b.old.mapM k = some c.old ∧ b.high.mapM (F.rename k) = some c.high

variable [LinearOrder α] [LinearOrder β]

def restrictFace (F : Face α) (P : α → Prop) : Face α := ⟨F.q,F.c,P,F.rename⟩

structure Segment (F : Face α) (G : Face β) (P : α → Prop) (Q : β → Prop)
    (f : α → Option β) : Prop where
  out : ∀ x, P x → ∃ y, f x = some y ∧ Q y ∧ (F.q.support x).mapM (F.c.moveSmall G.c) = some (G.q.support y)
  lt : ∀ x, P x → ∀ z, P z → x < z → ∀ y t, f x = some y → f z = some t → y < t

def Returns (P : α → Prop) (f : α → Option β) (g : β → Option α) :=
  ∀ x, P x → ∀ y, f x = some y → g y = some x

structure NaturalOn (F : Face α) (N : Names α) (G : Face β) (M : Names β) (P : α → Prop) (f : α → Option β) : Prop where
  dense : ∀ x, P x → ∀ y, f x = some y → (F.dense x).bind f = G.dense y
  rename : ∀ x, P x → ∀ y, f x = some y → ∀ k l, On N N k (F.q.support x) → On M M l (G.q.support y) →
    (∀ z ∈ F.q.support x, (k z).bind (F.c.moveSmall G.c) = (F.c.moveSmall G.c z).bind l) →
    ∀ u, F.rename k x = some u → P u → f u = G.rename l y
end R5Z.Cantor.Queries.LiftRun
