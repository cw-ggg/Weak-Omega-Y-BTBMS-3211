import R5ZCantorLiftFrontierInspect
/-! Diagnostics on the original machines. When the reading and physical order
conditions hold, failure of the global specification has a persistent witness
on one of the two least missing heads. -/
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Port forward backward limit inner)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZFrontBound (J Cut)
open Weak (Word)
open BTBMS (Forest)
variable {p : Port Word} {q : Port Forest}
local notation "P" => forward p q
local notation "Q" => backward q p
local notation "U" => PastY P Q
local notation "V" => PastB P Q

def CompleteY (p : Port Word) (q : Port Forest) (x : Word) :=
  Proceeds yRun bRun yFace bFace (forward p q) x (OutB (forward p q) x)

def CompleteB (p : Port Word) (q : Port Forest) (y : Forest) :=
  Proceeds bRun yRun bFace yFace (backward q p) y (fun u _ => OutY (backward q p) y u)

theorem Graded.closed (o : Graded p q U V)
    (a : ∀ x, EndY P Q x → CompleteY p q x) (b : ∀ y, EndB P Q y → CompleteB p q y) :
    Execution.Correct p q := by
  have left : ∀ x, yRun.Level yFace 0 x → U x := by
    by_contra no
    obtain ⟨x,h⟩ := first (well yRun wellY) no
    obtain ⟨v,_,_,c,s⟩ := a x h
    have g := o.issueY h c s
    have i := g.image Codec.words_ok Codec.forests_ok o.pair h
    have miss : ¬ (∀ y, bRun.Level bFace 0 y → V y) := fun f => i.outside (f _ i.live)
    obtain ⟨y,k⟩ := first (well bRun wellB) miss
    obtain ⟨u,_,_,d,w⟩ := b y k
    have j := o.issueB k d w
    have cmp := o.compare (.inr h) (.inr k) (.inl h) c.trace d.trace
    have le := h.le (j.image Codec.forests_ok Codec.words_ok o.pair.flip k)
    have eq : x = u := le_antisymm le (le_of_not_gt (mt cmp.1.mp (k.le i).not_gt))
    have ev : v = y := cmp.2.mp eq
    subst u v
    exact h.fresh ⟨_,_,o.pair.add h k g.trial.sound j.trial.sound g.tracks j.tracks,.inr rfl⟩
  have right : ∀ y, bRun.Level bFace 0 y → V y := by
    by_contra no
    obtain ⟨y,k⟩ := first (well bRun wellB) no
    obtain ⟨u,_,_,d,w⟩ := b y k
    have j := (o.issueB k d w).image Codec.forests_ok Codec.words_ok o.pair.flip k
    exact j.outside (left u j.live)
  have t := o.pair
  have h : U = yRun.Level yFace 0 := funext fun x => propext ⟨fun i => t.left.mem i,left x⟩
  have k : V = bRun.Level bFace 0 := funext fun y => propext ⟨fun j => t.right.mem j,right y⟩
  rw [h,k] at t
  have w : Terminals yRun bRun yFace bFace (limit yRun bRun P) (limit bRun yRun Q) :=
    ⟨t.send,t.back,t.undo⟩
  have z := laws w
  refine ⟨stable_of_core (core_limit weak_finite («P»:=P) (D:=bRun) z.weak),
    stable_of_core (core_limit ordinary_finite («P»:=Q) (D:=yRun) z.ordinary),?_⟩
  intro x i j n y e
  exact R5ZTipDepth.success.mp (t.undo x (level_zero.mpr ⟨i,j⟩) y (R5ZTipDepth.success.mpr ⟨n,e⟩))

theorem diagnose (o : Graded p q U V) (bad : ¬ Execution.Correct p q) :
    (∃ x, EndY P Q x ∧ ∃ n, ∀ m ≥ n, ready yRun bRun P m x = true ∧
      Fault yRun bRun yFace bFace P x (OutB P x) m) ∨
    (∃ y, EndB P Q y ∧ ∃ n, ∀ m ≥ n, ready bRun yRun Q m y = true ∧
      Fault bRun yRun bFace yFace Q y (fun u _ => OutY Q y u) m) := by
  by_contra no
  apply bad
  apply o.closed
  · intro x h
    by_contra fail
    have s := (level_zero.mp h.live).2
    obtain ⟨_,_,a⟩ := requestsY o.pair h (o.enterY _ (.inr h))
    obtain ⟨n,j⟩ := available_probe s a
    refine no (.inl ⟨x,h,n,fun m g => ?_⟩)
    have e := ((verdict s).mp (j m g)).1
    exact ⟨e,(inspect s e _).mpr fail⟩
  intro y k
  by_contra fail
  have s := (level_zero.mp k.live).2
  obtain ⟨_,_,a⟩ := requestsB o.pair k (o.enterB _ (.inr k))
  obtain ⟨n,j⟩ := available_probe s a
  refine no (.inr ⟨y,k,n,fun m g => ?_⟩)
  have e := ((verdict s).mp (j m g)).1
  exact ⟨e,(inspect s e _).mpr fail⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
