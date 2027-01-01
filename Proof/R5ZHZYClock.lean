import R5ZHZYClockGrid
import R5ZHZYFront
/-! 两个输入构造器的实际时钟。对接方块时仅另需旧式和完成表。 -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
namespace R5ZHZYClock
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WDescent R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover
open R5ZHZYCore (Clock RawData Middle)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {k b : ℕ}
local notation "H₀" => M.toHeadData
section
open R5ZHZYL
variable (X : Request M R decoder (R5WCrossJoin.query decoder extra) k)

def input (s : Price.Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) (k+1) b)
    (pi : (Num V → WithBot X.C) → O H₀) (p : Prices (M := M) X.audit s pi) :
    Ready (R5ZHZYLayout.input X s pi p) :=
  ready (Classical.choice (R5ZHZYLayout.grid X.gl)) (fun _ => rfl)

def actual (chosen : Chosen X)
    (bits : ∀ x : X.rows.Occ, Nonempty (Price.Digits R H₀ (k+1) b x.val.1 (R.S x.val.2))) :
    Ready (R5ZHZYLayout.actual X chosen bits) :=
  let d := digits X chosen bits
  input X d.choose d.choose_spec.choose d.choose_spec.choose_spec
end

section
open R5ZHZYFront
variable (X : Front M R k) (ok : ∀ j, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d j))
    (pi : (Num V → WithBot X.C) → O M.toHeadData)
    (p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi)

def front : Ready (assemble X ok pi p (R5ZHZYLayout.layout X.audit (quota X ok) pi p.1.read X.gl)) :=
  ready (Classical.choice (R5ZHZYLayout.grid X.gl)) (fun _ => rfl)

theorem priced (chosen : Chosen X.toBasis) :
    ∃ pi, ∃ p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi,
      let B := assemble X ok pi p (R5ZHZYLayout.layout X.audit (quota X ok) pi p.1.read X.gl)
      B.mid = X.mid.chosen ∧ beginning B = X.pre ∧ Nonempty (Ready B) := by
  obtain ⟨v,r⟩ := prices X chosen ok
  exact ⟨v,r,rfl,assembled X ok v r _,⟨front X ok v r⟩⟩
end

namespace Ready
variable {d : Num V → Num V} {u : Num V → Old V}
  {X : Input M.toHeadData R d u (k+1) b} (w : Ready X)
  {z : Old V} {W : X.E → Row M.toHeadData}
  (gl : Bare.Global M.toHeadData (k+2)) (raw : RawData w.clock z)
include gl raw

theorem squares (v : X.Done W) :
    Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) ∧
    ∀ e, X.startCut < e → ∀ a, Square V (R5ZHZYScan.Edge (X.T W e) a) :=
  R5ZHZYPanel.squares gl raw v (w.finish z)

theorem execute (mid : Middle X) :
    ∃ W, X.Done W ∧ Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) ∧
      ∀ e, X.startCut < e → ∀ a, Square V (R5ZHZYScan.Edge (X.T W e) a) := by
  obtain ⟨_,_,_,_,_,_,W,v,_⟩ := R5ZHZYCore.execute M gl raw mid
  exact ⟨W,v,w.squares gl raw v⟩

theorem assemble {I : Type} [LinearOrder I] {key : Old V → I} {r : Ranking H₀}
    (v : X.Done W) (l : X.Links W)
    (exit : ∀ a q, (W X.terminal).keep a → Issued H₀ a q → X.Exit key r W a q) :
    X.Local key r W :=
  R5ZHZYPanel.assemble gl raw v (w.finish z) l exit
end Ready
end
end R5ZHZYClock
