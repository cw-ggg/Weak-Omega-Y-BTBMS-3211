import R5ZCantorLiftFrontierReadings
/-! It suffices to examine the endpoints of the greatest paired interval.
Each nonempty endpoint needs a single reading, independently of the other. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit)
open R5ZHeadWF (yFace bFace wellY wellB)
open Weak (Word)
open BTBMS (Forest)
variable {P : Machine Word Forest} {Q : Machine Forest Word}

abbrev PastY (P : Machine Word Forest) (Q : Machine Forest Word) :=
  PairedDomain yRun bRun yFace bFace P Q
abbrev PastB (P : Machine Word Forest) (Q : Machine Forest Word) :=
  PairedDomain bRun yRun bFace yFace Q P
abbrev EndY (P : Machine Word Forest) (Q : Machine Forest Word) :=
  First (yRun.Level yFace 0) (PastY P Q)
abbrev EndB (P : Machine Word Forest) (Q : Machine Forest Word) :=
  First (bRun.Level bFace 0) (PastB P Q)

def ReadY (P : Machine Word Forest) (x : Word) :=
  ∃ v l r, Reading yRun bRun yFace bFace Y B P x v l r ∧ OutB P x v r

def ReadB (Q : Machine Forest Word) (y : Forest) :=
  ∃ u s t, Reading bRun yRun bFace yFace B Y Q y u s t ∧ OutY Q y u

theorem endpoints (o : Sight P Q (PastY P Q) (PastB P Q))
    (a : ∀ x, EndY P Q x → ReadY P x) (b : ∀ y, EndB P Q y → ReadB Q y) :
    PastY P Q = yRun.Level yFace 0 ∧ PastB P Q = bRun.Level bFace 0 := by
  have left : ∀ x, yRun.Level yFace 0 x → PastY P Q x := by
    by_contra no
    obtain ⟨x,h⟩ := first (well yRun wellY) no
    obtain ⟨v,l,r,c,s⟩ := a x h
    have p := o.forward h c s
    have i := p.image Codec.words_ok Codec.forests_ok o.pair h
    have miss : ¬ (∀ y, bRun.Level bFace 0 y → PastB P Q y) := fun f => i.outside (f _ i.live)
    obtain ⟨y,k⟩ := first (well bRun wellB) miss
    obtain ⟨u,m,t,d,w⟩ := b y k
    have q := o.backward k d w
    have cmp := o.compare (.inr h) (.inr k) (.inl h) c.trace d.trace
    have g := h.le (q.image Codec.forests_ok Codec.words_ok o.pair.flip k)
    have j := k.le i
    have eq : x = u := le_antisymm g (le_of_not_gt (mt cmp.1.mp j.not_gt))
    have ev : v = y := cmp.2.mp eq
    subst u v
    exact h.fresh ⟨_,_,o.pair.add h k p.trial.sound q.trial.sound p.tracks q.tracks,.inr rfl⟩
  refine ⟨funext fun x => propext ⟨fun i => o.pair.left.mem i,left x⟩,?_⟩
  suffices r : ∀ y, bRun.Level bFace 0 y → PastB P Q y from
    funext fun y => propext ⟨fun j => o.pair.right.mem j,r y⟩
  by_contra miss
  obtain ⟨y,k⟩ := first (well bRun wellB) miss
  obtain ⟨u,m,t,d,w⟩ := b y k
  have j := (o.backward k d w).image Codec.forests_ok Codec.words_ok o.pair.flip k
  exact j.outside (left u j.live)

theorem readings (o : Sight P Q (PastY P Q) (PastB P Q))
    (a : ∀ x, EndY P Q x → ReadY P x) (b : ∀ y, EndB P Q y → ReadB Q y) : Tests P Q := by
  obtain ⟨l,r⟩ := endpoints o a b
  have t := o.pair
  rw [l,r] at t
  have w : Terminals yRun bRun yFace bFace (limit yRun bRun P) (limit bRun yRun Q) := ⟨t.send,t.back,t.undo⟩
  have z := laws w
  refine ⟨stable_of_core (core_limit weak_finite (P:=P) (D:=bRun) z.weak),
    stable_of_core (core_limit ordinary_finite (P:=Q) (D:=yRun) z.ordinary),?_⟩
  intro x i j n y e
  exact R5ZTipDepth.success.mp (t.undo x (level_zero.mpr ⟨i,j⟩) y (R5ZTipDepth.success.mpr ⟨n,e⟩))
end R5Z.Cantor.Queries.LiftRun.Frontier
