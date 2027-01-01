import R5ZCantorLiftFrontierSearch
/-! The descent check examines children before the outer renaming of keys.
A child need not be stable. It must be finite and smaller in the original order. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine inner)
open R5ZTipDescent (Entry)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} [LinearOrder X] {F : Face X} {N : Names X}

def beforeChild (f : Recognizer F) (x z : X) : Bool :=
  decide (z < x) && f.real z && (F.q.support z).all (tagged F.c)

theorem prior_iff (f : Recognizer F) (h : F.c.Correct N) (x z : X) :
    beforeChild f x z = true ↔ F.Fin z ∧ z < x := by
  simp only [beforeChild,Bool.and_eq_true,List.all_eq_true,tagged_iff h,f.spec,decide_eq_true_eq,Face.Fin,Tagged]
  exact ⟨fun a => ⟨⟨a.1.2,a.2⟩,a.1.1⟩,fun a => ⟨⟨a.2,a.1.1⟩,a.1.2⟩⟩

def descends (A : LiftRun X) (f : Recognizer F) (P : Machine X Z) (x : X) : Bool :=
  !(live A f x) || (inner P x).all (beforeChild f x)

theorem descends_iff (A : LiftRun X) (f : Recognizer F) (h : F.c.Correct N) (P : Machine X Z) (x : X) :
    descends A f P x = true ↔ (A.Level F 0 x → Entry F P x) := by
  simp only [descends,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,prior_iff f h,Entry]
  rw [←live_iff A f h]
  cases live A f x <;> simp

theorem descent_iff (A : LiftRun X) (f : Recognizer F) (h : F.c.Correct N) (P : Machine X Z) :
    (∀ x, descends A f P x = true) ↔ R5ZTipDescent.Initial A F P := by
  simp only [descends_iff A f h,level_zero,R5ZTipDescent.Initial,and_imp]

def Starts (L : Machine Word Forest) (M : Machine Forest Word) :=
  R5ZTipDescent.Initial yRun yFace L ∧ R5ZTipDescent.Initial bRun bFace M

variable {L : Machine Word Forest} {M : Machine Forest Word}

theorem Starts.reached (s : Starts L M) : Reached L M :=
  descending (fun x h => s.1 x h.live.fin (level_zero.mp h.live).2)
    (fun y k => s.2 y k.live.fin (level_zero.mp k.live).2)

variable (f : Recognizer yFace) (g : Recognizer bFace)

def inspectAt (L : Machine Word Forest) (M : Machine Forest Word) (q : Query) : Bool :=
  descends yRun f L q.left && descends bRun g M q.right && !examine f g L M q

theorem inspectAll : (∀ i, inspectAt f g L M (ask i) = true) ↔ Starts L M ∧ Tests L M := by
  constructor
  · intro e
    have ok (q : Query) := e q.number
    simp only [Query.read,inspectAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have t : Starts L M := ⟨(descent_iff yRun f Codec.words_ok L).mp fun x => (ok ⟨0,x,.empty⟩).1.1,
      (descent_iff bRun g Codec.forests_ok M).mp fun y => (ok ⟨0,[],y⟩).1.2⟩
    refine ⟨t,?_⟩
    by_contra b
    obtain ⟨n,x,y,h⟩ := (detected f g L M t.reached).mp b
    have z : true = false := h.symm.trans (ok ⟨n,x,y⟩).2
    contradiction
  rintro ⟨s,a⟩ i
  have h : examine f g L M (ask i) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun j => refuted f g L M _ j a
  simp [inspectAt,h,(descent_iff yRun f Codec.words_ok L).mpr s.1,
    (descent_iff bRun g Codec.forests_ok M).mpr s.2]
end R5Z.Cantor.Queries.LiftRun.Frontier
