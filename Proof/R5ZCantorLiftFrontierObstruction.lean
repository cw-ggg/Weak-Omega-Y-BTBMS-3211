import R5ZCantorLiftFrontierSamples
/-! Necessary and sufficient tests on successful or settled probes. The only
progress question is whether a first missing head has a ready budget. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZTipDescent (Entry)
open Weak (Word)
open BTBMS (Forest)
variable {L : Machine Word Forest} {M : Machine Forest Word}

abbrev TrialAt (L : Machine Word Forest) (M : Machine Forest Word) :=
  Screen yRun bRun yFace bFace L M

def Reached (L : Machine Word Forest) (M : Machine Forest Word) :=
  (∀ x, EndY L M x → ∃ n, ready yRun bRun L n x = true) ∧
  (∀ y, EndB L M y → ∃ n, ready bRun yRun M n y = true)

theorem descending (f : ∀ x, EndY L M x → Entry yFace L x)
    (g : ∀ y, EndB L M y → Entry bFace M y) : Reached L M := by
  have t : Paired yRun bRun yFace bFace L M (PastY L M) (PastB L M) := maximal
  constructor
  · intro x h
    obtain ⟨_,_,a⟩ := requestsY t h (f x h)
    have s := (level_zero.mp h.live).2
    obtain ⟨n,j⟩ := available_probe s a
    exact ⟨n,((verdict s).mp (j n le_rfl)).1⟩
  intro y k
  obtain ⟨_,_,a⟩ := requestsB t k (g y k)
  have s := (level_zero.mp k.live).2
  obtain ⟨n,j⟩ := available_probe s a
  exact ⟨n,((verdict s).mp (j n le_rfl)).1⟩

theorem covered {X Z : Type} [LinearOrder X] [LinearOrder Z] {A : LiftRun X} {D : LiftRun Z}
    {F : Face X} {G : Face Z} {P : Machine X Z} (o : AtStable A D F G P)
    {x : X} (h : A.Level F 0 x) : ∃ n, ready A D P n x = true := by
  have s := (level_zero.mp h).2
  obtain ⟨k,y,e,_⟩ := o.out x h.fin s
  obtain ⟨n,c⟩ := settled_some s (success.mpr ⟨k,e⟩)
  exact ⟨n,((verdict s).mp c).1⟩

theorem checked_iff : Tests L M ↔ Reached L M ∧ ∀ n, TrialAt L M n := by
  constructor
  · intro o
    exact ⟨⟨fun _ h => covered o.1 h.live,fun _ k => covered o.2.1 k.live⟩,screen o⟩
  rintro ⟨r,a⟩
  have t : Paired yRun bRun yFace bFace L M (PastY L M) (PastB L M) := maximal
  have left : ∀ x, yRun.Level yFace 0 x → PastY L M x := by
    by_contra no
    obtain ⟨x,h⟩ := first (well yRun wellY) no
    obtain ⟨v,f,i,p⟩ := supplied Codec.words_ok Codec.forests_ok t a h (r.1 x h)
    have miss : ¬ (∀ y, bRun.Level bFace 0 y → PastB L M y) := fun b => p.outside (b _ p.live)
    obtain ⟨y,k⟩ := first (well bRun wellB) miss
    obtain ⟨u,g,j,q⟩ := supplied Codec.forests_ok Codec.words_ok t.flip (fun n => (a n).flip) k (r.2 y k)
    have l := sampled a h.live k.live f g
    have e : x = u := le_antisymm (h.le q) (le_of_not_gt (mt l.1.mp (k.le p).not_gt))
    have d := l.2.mp e
    subst u v
    exact h.fresh ⟨_,_,t.add h k f g i j,.inr rfl⟩
  have right : ∀ y, bRun.Level bFace 0 y → PastB L M y := by
    by_contra no
    obtain ⟨y,k⟩ := first (well bRun wellB) no
    obtain ⟨u,_,_,q⟩ := supplied Codec.forests_ok Codec.words_ok t.flip (fun n => (a n).flip) k (r.2 y k)
    exact q.outside (left u q.live)
  have h : PastY L M = yRun.Level yFace 0 := funext fun x => propext ⟨fun i => t.left.mem i,left x⟩
  have k : PastB L M = bRun.Level bFace 0 := funext fun y => propext ⟨fun i => t.right.mem i,right y⟩
  rw [h,k] at t
  have w : Terminals yRun bRun yFace bFace (limit yRun bRun L) (limit bRun yRun M) :=
    ⟨t.send,t.back,t.undo⟩
  have z := laws w
  refine ⟨stable_of_core (core_limit weak_finite (P:=L) (D:=bRun) z.weak),
    stable_of_core (core_limit ordinary_finite (P:=M) (D:=yRun) z.ordinary),?_⟩
  intro x i j n y e
  exact success.mp (t.undo x (level_zero.mpr ⟨i,j⟩) y (success.mpr ⟨n,e⟩))
end R5Z.Cantor.Queries.LiftRun.Frontier
