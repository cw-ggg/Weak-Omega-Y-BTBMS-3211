import R5ZHZYFrontResources
import R5ZHZYFrontJoin
/-! 反例列的初切，以及从有限块行读取中切后的定价和接合。 -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WLogic R5WFreeze R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover
open R5ZHZYTrace (Tab Rules Run Solves finite_blocks Expressed spread_at vec)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {ℓ m b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d t : Num V → Num V}
local notation "H₀" => M.toHeadData

theorem column (gl : Bare.Global H₀ (ℓ+2)) (names : BareRun.Named H₀)
    (col : Column R H₀ decoder tests d t)
    (h : let A := R.toRaw; letI := numOrder H₀; KeyDecode.Numbers A) (mix : NatPlus.Mixed H₀ R.toRaw)
    (pass : ∀ i, (R5ZHZYScr.screen m b).pass (Tests V) (d i)) :
    ∃ X : Base M R ℓ, X.d = d ∧ X.t = t ∧ X.names = names ∧ Chosen X ∧ Selected X ∧
      Disjoint (R5WBlocks.pool R X.d H₀ X.key X.r).member X.pre.raw.member ∧
      Square V (fun x y => X.pre.p.rank x ≤ X.pre.p.rank y) ∧
      R5WFreeze.Seed R H₀ decoder X.u ∧
      (let h₁ := X.pre.h; let J := X.pre.D; let A := R.toRaw; letI := numOrder H₀; letI := numBot (H := H₀) h₁;
       J.shift = (PA.numbers A).plus) ∧
      ∃ ok : ∀ i, (R5ZHZYScr.screen m b).pass (Tests V) (X.d i),
      ∀ Y : Mid X.pre.pick, let A : Front M R ℓ := ⟨X,Y⟩
        ∃ pi, R5ZHZYL.Prices (M := M) A.audit (quota A ok) pi := by
  obtain ⟨X,e,r,n,c,v,s,shift⟩ := prepare gl names col h mix
  have ok : ∀ i, (R5ZHZYScr.screen m b).pass (Tests V) (X.d i) := by rw [e];exact pass
  refine ⟨X,e,r,n,c,selected X v s,disjoint X,priority X v,s,shift,ok,?_⟩
  intro Y A
  exact prices A c ok

variable (X : Base M R ℓ) (chosen : Chosen X)
    (ok : ∀ i, (R5ZHZYScr.screen m b).pass (Tests V) (X.d i))

include chosen in
/-- 先在旧部有限块上求值。只要求指定行的右端公式计算中切选位。
    有该公式时，无须把运行、旧迹、低槽坐标或配额作为输入。 -/
theorem program (f : Rules (ℓ+1)) (z : Old V) (q : O H₀)
    (w : Tab H₀ (ℓ+1) → BareRows H₀)
    (formula : ∀ T x, R5ZHZYTrace.clause f z T 0 q x ↔ (X.pre.middle (w T)).take x) :
    ∃ T : Tab H₀ (ℓ+1), Run f z T ∧
      ∃ Y : Mid X.pre.pick, Y.chosen = T 0 q ∧
      let A : Front M R ℓ := ⟨X,Y⟩
      ∃ pi, ∃ p : R5ZHZYL.Prices (M := M) A.audit (quota A ok) pi,
      ∀ L : Layout (Price.index A.audit (quota A ok) pi),
        let B := assemble A ok pi p L
        B.mid = T 0 q ∧ B.D = X.pre.D ∧
        ∀ W : B.E → Row H₀, W B.startCut = B.plan.next W B.startCut →
          W (middle B.code) = B.plan.next W (middle B.code) → readBare B.code W = w T →
          W B.startCut = X.pre.W () ∧ (W (middle B.code)).take = B.mid := by
  obtain ⟨T,t,_⟩ := finite_blocks M X.gl f z
  have eq (x) := (t.solves 0 q x).trans (formula T x)
  have r : Expressed T (X.pre.middle (w T)).take :=
    ⟨1,.row 0 (fun _ => 1) 0,vec q,fun x => (spread_at T 0 q x).trans (eq x)⟩
  let Y := X.pre.fromTrace (w T) t r
  have e : Y.chosen = T 0 q := funext fun x => propext (eq x).symm
  refine ⟨T,t,Y,e,?_⟩
  intro A
  obtain ⟨pi,p⟩ := prices A chosen ok
  exact ⟨pi,p,fun L => ⟨e,rfl,transfer A ok pi p L (w T) rfl⟩⟩
end
end R5ZHZYFront
