import R5ZCantorLiftFrontierLocal
/-! Simultaneous recursion from two local assemblies and one mixed pair of forests. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit Lift Crown)
open R5ZTipDescent (Keeps)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α}

def Assemble (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  ∀ U V, Paired A D F G P Q U V → ∀ x, First (A.Level F 0) U x →
    ∃ y l r, LocalStep A D F G P U V x y l r

def CompareBoth (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  ∀ U V, Paired A D F G P Q U V → ∀ x, First (A.Level F 0) U x →
    ∀ y, First (D.Level G 0) V y → ∀ u v l r s t,
      LocalStep A D F G P U V x v l r → LocalStep D A G F Q V U y u s t →
      Compared x u v y l t r s

theorem Assemble.next (a : Assemble A D F G P Q) (j : Lift A D F.Fin)
    (k : Keeps A F) (o : Crown A F.Fin) : Next A D F G P Q := by
  intro U V p x h
  obtain ⟨y,l,r,t⟩ := a U V p x h
  exact ⟨_,t.candidate j k o p h⟩

theorem CompareBoth.cross (a : Assemble A D F G P Q) (b : Assemble D A G F Q P)
    (c : CompareBoth A D F G P Q) : Cross A D F G P Q := by
  intro U V p x h y k u v g j
  obtain ⟨v',l,r,i⟩ := a U V p x h
  obtain ⟨u',s,t,o⟩ := b V U p.flip y k
  obtain ⟨_,_,m⟩ := g.trace h
  obtain ⟨_,_,n⟩ := j.trace k
  obtain rfl := (m.unique i.trace).2.2
  obtain rfl := (n.unique o.trace).2.2
  have e := (c U V p x h y k u v l r s t i o).order
  exact ⟨e.1,swapOrder e⟩

open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Port forward backward liftY liftB crownY crownB)
open Weak (Word)
open BTBMS (Forest)

theorem books {p : Port Word} {q : Port Forest}
    (a : Assemble yRun bRun yFace bFace (forward p q) (backward q p))
    (b : Assemble bRun yRun bFace yFace (backward q p) (forward p q))
    (c : CompareBoth yRun bRun yFace bFace (forward p q) (backward q p)) : Execution.Correct p q :=
  correct ⟨a.next liftY R5ZTipDescent.weak crownY,b.next liftB R5ZTipDescent.ordinary crownB,
    c.cross a b⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
