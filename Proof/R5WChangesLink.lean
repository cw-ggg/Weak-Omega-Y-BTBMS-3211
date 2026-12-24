import R5WChangesRename
import R5WChangesBoundary

/-! Read all candidates in one layer through a common frozen comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WHistory (Answer Parent Listed Attached reply)
noncomputable section
variable {U X A C K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder C] [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {E : Events V (R5WChart.Event P)} {F : Setup E H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y f : Old V} {z w i j l k : Num V} {a b : O H} {e : R5WChart.Event P}

def Render.image {t : Num V} (r : Render R H K x t) (i : Num V) (a : K) :=
  r.valid i ∧ r.key i = a

abbrev text (R : RawModel (Tests V)) (s i k : Num V) :=
  whole R s i (suffix R (R.pair (get R s i) k))

abbrev liftTo (R : RawModel (Tests V)) (i t c : Num V) :=
  R.left (R5WHistory.move R (R.S i) (R5WHistory.diff R (R.pair t i)) c)

/-- Pointwise prices and the literal key at each physical prefix. Neither
the equality of the retained suffix nor the comparison is required. -/
structure Link (R : RawModel (Tests V)) (B : R5WChart.Scan P D) (keys : Keys V K)
    (T : R5WChart.Event P → Fibre H K (O H)) (e : R5WChart.Event P) (x : Old V)
    (z s k : Num V) where
  code : Render R H K x (phys R z)
  root : code.image (text R s (phys R z) (B.cut e x)) (keys.value x (B.cut e x))
  prices : ∀ i y, i < phys R z → Record R H x z i y → (T e).member y →
    ∀ j, B.spent e y j ↔ j < count R s (phys R z) k i
  read : ∀ i y, i < phys R z → Record R H x z i y → (T e).member y →
    let c := text R s i (B.cut e y)
    (∀ j ≤ c, R5WHistory.Shift R (R.S i) (R5WHistory.diff R (R.pair (phys R z) i)) j) →
      code.image (liftTo R i (phys R z) c) (keys.value y (B.cut e y))

variable {s p r o : Num V} {m : Nat} {A₀ : R5WCode.Decoder m}
  {panel : Panel R B (F.actual (view V g)) A C}
  (matchF : Matches R names ad B keys F) (rows : PhysicalRow panel)
  (q : Link R B keys (F.actual (view V g)) e x z s k)
include q

theorem Link.cursor (names : BareRun.Named H) (lt : i < phys R z) (rec : Record R H x z i y)
    (live : (F.actual (view V g) e).member y) : B.cut e y = count R s (phys R z) k i := by
  have eq (j) : j < B.cut e y ↔ j < count R s (phys R z) k i := by
    rw [← congrFun (congrFun R.less j) (B.cut e y)]
    exact (num_lt names _ _).trans ((B.slot e y j).trans (q.prices i y lt rec live j))
  exact le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false)
    (le_of_not_gt fun h => ((eq _).mpr h).false)

include matchF

theorem Link.align (attach : Attached R s (R5WBranches.base R z) (word R z) s)
    (zh : col R z < len R (word R z)) (h : Boundary R o) (seen : Listed R o p s) (ix : phys R z < len R s)
    (l : k < len R (get R s (phys R z))) (rows : PhysicalRow panel)
    (lt : i < phys R z) (rec : Record R H x z i y) (live : (F.actual (view V g) e).member y) :
    let out := reply R (query R s (phys R z) k) i
    used R H x out ∧ lookup R H x out = (F.raw e).name y ∧ ∀ j, out = R.S j → j < i := by
  have ans := (Boundary.read R h seen ix l lt).2
  rw [← q.cursor names lt rec live] at ans
  obtain ⟨w,f,load,sw,rfl,cp⟩ := rec
  have wh := (actual_lt sw lt).trans zh
  have atW : get R s (phys R w) = head R w := by
    unfold phys R5WPool.number head
    rw [show R5WPool.bottom R (loc R w) = R5WBranches.base R z from sw.2,sw.1]
    exact attach.2.2 _ wh
  rw [atW] at ans
  exact readable matchF rows live load cp ans

theorem Link.compare (strict : StrictMonoOn (lookup R H x) (used R H x))
    (boundary : Boundary R o) (h : Check R A₀ o) (seen : Listed R o (R5WBranches.base R z) s)
    (ix : phys R z < len R s) (par : Parent R (get R s (phys R z)) k p) (mt : p < phys R z)
    (next : B.cut e x = R.S k) (ans : Answer R (get R s (phys R z)) (R.S k) r)
    (route : OnRoute R (query R s (phys R z) k) (phys R z) p r i)
    (rec : Record R H x z i y) (live : (F.actual (view V g) e).member y)
    (exit : reply R (query R s (phys R z) k) i = r) : (F.raw e).key x < (F.raw e).key y := by
  have bi : R5WBranches.base R z ≤ i := by
    obtain ⟨w,_,_,e,rfl,_⟩ := rec
    rw [← e.2];exact base_le R _ _
  obtain ⟨sh,c₁,c₂,lt⟩ := Check.read R A₀ h seen ix (base_le R _ _) par mt route.1 bi route.2.1 (exit.symm ▸ ans)
  have eq : mother R s (phys R z) k i = text R s i (B.cut e y) := by
    rw [mother,(Boundary.read R boundary seen ix par.1 route.1).1.2,← q.cursor names route.1 rec live]
  rw [eq] at sh
  have f := q.root
  rw [next] at f
  rw [raised,eq] at lt c₂
  rw [matchF.table]
  change keys.value x (B.cut e x) < keys.value y (B.cut e y)
  rw [next]
  obtain ⟨a,h₁⟩ := f
  obtain ⟨b,h₂⟩ := q.read i y route.1 rec live sh
  rw [← h₁,← h₂]
  exact q.code.compare A₀ names strict a b c₁ c₂ lt
end
end R5WChanges
