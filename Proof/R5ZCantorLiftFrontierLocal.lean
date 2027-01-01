import R5ZCantorLiftFrontierForest
import R5ZFrontGate
/-! The postponed outer check can be made after comparing an actual candidate
    with the earlier readings. Both sides may have different comparison books. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit Lift Crown)
open R5ZTipDescent (Entry Keeps)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α} {U : α → Prop} {V : β → Prop}
  {x : α} {y : β} {l : Trees α} {r : Trees β}

def Earlier (D : LiftRun β) (G : Face β) (V : β → Prop) (y : β) :=
  ∀ t, G.Fin t → (∀ k, First (D.Level G 0) V k → t < k) → t < y

structure Pending (D : LiftRun β) (G : Face β) (V : β → Prop) (y : β) : Prop where
  separate : (∀ b, V b → b < y) → Earlier D G V y
  finish : Earlier D G V y → G.real y

structure LocalStep (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (U : α → Prop) (V : β → Prop) (x : α) (y : β)
    (l : Trees α) (r : Trees β) : Prop where
  enter : Entry F P x
  trace : Trace A D P x y l r
  support : Tracks F G x y
  pending : Pending D G V y
  earlier : ∀ a, U a → ∀ b t u, Trace A D P a b t u → Compared a x b y t l u r

theorem LocalStep.after (a : LocalStep A D F G P U V x y l r) (p : Paired A D F G P Q U V)
    (h : First (A.Level F 0) U x) : ∀ z, U z → ∀ w, limit A D P z = some w → w < y := by
  intro z i w e
  obtain ⟨t,u,k⟩ := Paired.old p i e
  exact (a.earlier z i w t u k).order.1.mp (h.above p.left i)

theorem LocalStep.candidate (a : LocalStep A D F G P U V x y l r)
    (j : Lift A D F.Fin) (k : Keeps A F) (o : Crown A F.Fin)
    (p : Paired A D F G P Q U V) (h : First (A.Level F 0) U x) : Candidate A D F G P U x y := by
  have g := a.after p h
  refine ⟨a.trace.trial j k o h a.enter,a.pending.finish (a.pending.separate ?_),a.support,g⟩
  intro w i
  obtain ⟨z,e,v,_⟩ := p.back.out w i
  exact g z v w (p.redo w i z e)

open R5ZHeadWF (yFace bFace)

theorem pendingY {V : Weak.Word → Prop} {z : BTBMS.Forest} {w : Weak.Word}
    (f : bFace.Fin z) (s : R5ZFrontGate.Shape w) (t : Tracks bFace yFace z w)
    (v : Earlier yRun yFace V w → R5ZRenameY.Visible w) : Pending yRun yFace V w := by
  have u := (R5ZTipTails.move_indices Codec.forests_ok Codec.words_ok f.2 t).1
  exact ⟨fun a _ => R5ZFrontGate.frontier s u a,fun h => (R5ZFrontGate.real_iff s).mpr (v h)⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
