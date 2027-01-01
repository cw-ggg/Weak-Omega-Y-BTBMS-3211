import R5ZHZYFrontMeet
/-! 定价以前已算出的初切和中切，在实付价格装入后仍给相同的两行。 -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WLogic R5WFreeze R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {m b : ℕ}
section
variable (B : Input H R d u m b) (W : B.E → Row H)

def beginning : Start R B.names B.ad B.k := ⟨B.h,B.D,B.adm,B.cost⟩

theorem start_raw : B.plan.raw B.startCut = (beginning B).raw := by
  have c : B.cursor B.startCut = Start.cursor R B.names := funext (B.layout.first_cut B.rising)
  change (R5WCrossStep.origin R B.names B.ad).raw
    (fun _ : Unit => fun x => label R H x (B.cursor B.startCut x))
    (fun _ x => B.k.value x (B.cursor B.startCut x)) (fun _ => B.cost.size) () = _
  rw [c]; rfl

theorem middle_raw : B.plan.raw (middle B.code) = (beginning B).atClear.raw true := by
  have c : B.cursor (middle B.code) = (rows R B.names).clear := funext (B.layout.middle_cut B.rising)
  change (R5WCrossStep.origin R B.names B.ad).raw
    (fun _ : Unit => fun x => label R H x (B.cursor (middle B.code) x))
    (fun _ x => B.k.value x (B.cursor (middle B.code) x)) (fun _ => B.cost.size) () = _
  rw [c]; rfl

theorem first_eq : B.plan.next W B.startCut = (beginning B).W () := by
  refine equalNext B.plan (beginning B).plan W (Start.empty H) B.plan.first
    (beginning B).plan.first rfl rfl rfl (start_raw B) (iff_of_true rfl rfl) ?_
  rw [past_first,past_first]

theorem middle_eq (start : W B.startCut = B.plan.next W B.startCut) :
    B.plan.next W (middle B.code) = (beginning B).middle (readBare B.code W) := by
  refine equalNext B.plan (beginning B).atClear W _ _ true rfl rfl rfl (middle_raw B)
    (iff_of_false (fm B.code).ne' (show true ≠ false by decide)) ?_
  rw [collect_eq,past_const]
  exact congrArg (fun z => collect z (readBare B.code W)) (start.trans (first_eq B W))
end

variable {M : Bare.Ground V} {ℓ : ℕ}
local notation "H₀" => M.toHeadData
abbrev Front (M : Bare.Ground V) (R : RawModel (Tests V)) (ℓ : ℕ) :=
  Request M R decoder (R5WCrossJoin.query decoder extra) ℓ

variable (X : Front M R ℓ) (ok : ∀ j, (R5ZHZYScr.screen m b).pass (Tests V) (X.d j))
    (pi : (Num V → WithBot X.C) → O M.toHeadData)
    (p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi)
    (L : Layout (Price.index X.audit (quota X ok) pi))

def assemble (pi : (Num V → WithBot X.C) → O M.toHeadData) (p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi)
    (L : Layout (Price.index X.audit (quota X ok) pi)) : R5ZHZYScan.Input M.toHeadData R X.d X.u m b :=
  ⟨X.names,X.pre.h,X.pre.D,X.pre.adm,X.src,X.b,X.sound,X.ad,X.pool,
    X.A,X.B,X.C,X.K,X.ord,X.P,X.k,X.p,X.trim,X.top,X.read,X.mid.chosen,
    X.mid.read,X.audit,quota X ok,pi,p.2.1,L⟩

theorem assembled : beginning (assemble X ok pi p L) = X.pre := by
  change (⟨X.pre.h,X.pre.D,X.pre.adm,R5WCrossSize.rank R X.names X.p⟩ : Start R X.names X.ad X.k) = _
  rw [← X.costEq]

/-- 供整表接合，只需核对裸切的输出，不必另证中切命中集合等式。 -/
theorem transfer (w : BareRows H₀) (mid : X.mid.chosen = (X.pre.middle w).take) :
    let B := assemble X ok pi p L
    ∀ W : B.E → Row H₀, W B.startCut = B.plan.next W B.startCut →
      W (middle B.code) = B.plan.next W (middle B.code) → readBare B.code W = w →
      W B.startCut = X.pre.W () ∧ (W (middle B.code)).take = B.mid := by
  intro B W a b r
  have eq : beginning B = X.pre := assembled X ok pi p L
  have s := a.trans (first_eq B W)
  have t := b.trans (middle_eq B W a)
  rw [eq] at s
  rw [r,eq] at t
  exact ⟨s,(congrArg Row.take t).trans mid.symm⟩

/-- 完整解的前两项资料直接给出 Done 的中切字段。 -/
theorem done (w : BareRows H₀) (mid : X.mid.chosen = (X.pre.middle w).take) :
    let B := assemble X ok pi p L
    ∀ W : B.E → Row H₀, B.plan.Runs W → Plan.Visible B.layout.events W →
      readBare B.code W = w → B.Done W := by
  intro B W r v h
  exact ⟨r,v,(transfer X ok pi p L w mid W (r _) (r _) h).2⟩
end
end R5ZHZYFront
