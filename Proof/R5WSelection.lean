import R5WSelectionTable
import R5WSelectionFields

/-! 同一实际价格档案下的未截短查询。原表和新表的干净执行逐位相等。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WFreeze (Keys rank selected slots)
open R5WChart (grid Event)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V))
variable {n : ℕ} {K : Type} [LinearOrder K] {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {A : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {A₁ B C : Type} [LinearOrder A₁] [LinearOrder B] [LinearOrder C]
  {P : R5WKeys.Parts M.toHeadData A₁ B} {alpha : R5WPrices.Alphabet A₁ C}
  {decoder : R5WCode.Decoder n} {a : R5WPrices.Audit R decoder P alpha (selected R names ad k p h F adm)}
  (c : R5WPrices.Archive a L) (prices : ∀ i, Prices (L i))

local notation "S₀" => R5WFreeze.setup R names ad k p h F adm c.groups prices
local notation "Z₀" => c.groups.source prices
local notation "scan₀" => c.groups.scan (grid M) prices
local notation "cut₀" => cut R decoder names P c.groups (grid M) prices
local notation "T₀" => table R names ad k (rank R names p) cut₀
local notation "g₀" => Classical.choose (execute M S₀)

theorem readable : TableData (R5WChart.events Z₀ (grid M)) T₀ :=
  data R names ad k _ _ (read R decoder names P _ _ prices c.paid (fun _ => rfl))

local notation "read₀" => readable R names ad k p h F adm c prices

def setup := refill S₀ T₀ read₀

def stage := R5WChart.stage Z₀ (slots R names) T₀ read₀ (rank R names p)

local notation "S₁" => setup R names ad k p h F adm c prices

theorem first : (S₀).raw (S₀).first = T₀ (S₀).first := by
  have q : cut₀ (S₀).first = (scan₀).cut (S₀).first :=
    early R decoder names P _ _ prices (R5WChart.bottom _ _)
  exact congrArg (R5WFreeze.sheet R names ad k p) q.symm

theorem same_cut (e : Event Z₀) (x : Old V) (m : ((S₀).base (view V g₀) e).member x) :
    cut₀ e x = (scan₀).cut e x := by
  apply exact_cut R decoder names P _ _ prices c.paid (fun _ => rfl) rfl
  intro l
  have u := ((S₀).merge_eq (execute M S₀).choose_spec.1 _ _).mp (m.2 _ l)
  let B := R5WFreeze.bareSetup R names ad k p h F adm
  have chosen : R5WChart.pickedAt B (execute M B).choose x := by
    unfold R5WChart.pickedAt
    have eq : B.picked (view V (execute M B).choose) (R5WChart.middle _) =
        (S₀).picked (view V g₀) (R5WChart.middle _) :=
      R5WChart.same_middle c.groups prices (slots R names) (R5WFreeze.sheet R names ad k p)
        B.data (S₀).data (rank R names p) names h F adm
    exact (congrFun eq x).symm ▸ u
  exact if_pos chosen

theorem covers : Covers S₀ g₀ T₀ := by
  refine ⟨first R names ad k p h F adm c prices,fun e x m => ?_⟩
  have q := same_cut R names ad k p h F adm c prices e x m
  exact ⟨congrArg (R5WFreeze.label R M.toHeadData x) q.symm,congrArg (k.value x) q.symm⟩

local notation "w₀" => covers R names ad k p h F adm c prices

theorem same_execute : (execute M S₁).choose = g₀ := (w₀).execute_eq read₀

theorem same : let W := view V g₀
    (S₁).run g₀ ∧ Clean V (S₁).grid.d g₀ ∧ (S₀).kept W = (S₁).kept W ∧
    (S₀).picked W = (S₁).picked W ∧ ∀ e, Agree ((S₀).actual W e) ((S₁).actual W e) := by
  obtain ⟨r,t,_⟩ := (execute M S₀).choose_spec
  exact ⟨(w₀).run read₀ r,t,rfl,funext fun e => funext fun x => propext ((w₀).picked read₀ e x),
    (w₀).actual read₀⟩

/-- 真实档案的全域物理图。无需中切已选位的旧集。 -/
theorem squares (priority : OnSquares M (fun x y =>
      (rank R names p).rank x ≤ (rank R names p).rank y)) (keys : R5WKeys.Reads R P k) :
    R5WLimits.Physical M S₁ :=
  physical R (m := names) (a := ad) (k := k) (f := cut₀) rfl priority (R5WKeys.localKey names keys)
    (local_read R decoder names P c.groups (grid M) prices c.paid (fun _ => rfl) rfl)

theorem rest : let T := (S₁).actual (view V g₀)
    ∀ u e, u ≤ e → ∀ x, (T e).member x → (scan₀).cut u x = (scan₀).cut e x →
      (T u).name x = (T e).name x ∧ (T u).key x = (T e).key x := by
  intro T u e l x m eq
  have b := ((w₀).actual read₀ e).mem x |>.mpr m
  have z : ((S₀).base (view V g₀) u).member x := by
    rcases l.eq_or_lt with rfl|s
    · exact b.1
    have r := (execute M S₀).choose_spec.1
    have v := ((S₀).merge_eq r u x).mp (b.1.2 u s)
    obtain ⟨_,q,rfl⟩ := (S₀).picked_bad r v
    exact (q.2.1 _).1.1
  have f : cut₀ u x = cut₀ e x := (same_cut R names ad k p h F adm c prices u x z).trans
    (eq.trans (same_cut R names ad k p h F adm c prices e x b.1).symm)
  exact ⟨congrArg (R5WFreeze.label R M.toHeadData x) f,congrArg (k.value x) f⟩

theorem registered : let W := view V g₀
    (S₁).Frozen W ∧ Nonempty (Cursors M.toHeadData ((S₁).actual W)) ∧
    (∀ x, ((S₁).raw (R5WChart.last _)).name x = ⊥) ∧
    (∀ e x y, (S₁).p.rank x ≤ (S₁).p.rank y → ((S₁).actual W e).size x ≤ ((S₁).actual W e).size y) := by
  intro W
  refine ⟨fun e x _ => R5WFreeze.support R x (cut₀ e x),
    ⟨(scan₀).cursors _ (rest R names ad k p h F adm c prices)⟩,fun x => ?_,
    fun _ _ _ t => (rank R names p).sizeFirst _ _ t⟩
  apply R5WFreeze.last_label R (k := cut₀ (R5WChart.last _) x)
  intro z f l
  rw [finish]
  exact congrArg (fun v => R5WInternal.len R (R5WBranches.head R v)) (R5WFreeze.address_eq R l)

theorem laws {J Y : Type} [LinearOrder J] [LinearOrder Y] (Z : Table (Old V) Unit J Y) :
    (stage R names ad k p h F adm c prices).Laws names h Z F adm ↔
    Nonempty (R5WModelReview.Fields (M := M) S₁ g₀ (R5WChart.last _) Z) := by
  rw [← same_execute R names ad k p h F adm c prices]
  exact R5WChart.laws_iff Z₀ (slots R names) T₀ read₀ (rank R names p) names h F adm Z

open R5WLimits in
/-- 原表上的两类相邻测试和极限测试直接供新表使用。 -/
theorem result (priority : OnSquares M (fun x y =>
      (rank R names p).rank x ≤ (rank R names p).rank y)) (keys : R5WKeys.Reads R P k)
    (bare : ∀ i j, PairAt S₀ g₀ (R5WChart.empty Z₀ i j false) (R5WChart.empty Z₀ i j true))
    (word : ∀ x, PairAt S₀ g₀ (R5WChart.paid Z₀ x false) (R5WChart.paid Z₀ x true))
    (lim : ∀ t : Event Z₀, t = R5WChart.middle _ ∨ (∃ x, t = R5WChart.paid _ x false) ∨ t = R5WChart.last _ →
      Nonempty (Set.Iio t) → (∀ u, u < t → ∃ v, u < v ∧ v < t) →
      ¬ Wide M.toHeadData (R5WChart.events Z₀ (grid M)) t → ∀ a,
      Falling ((S₀).actual (view V g₀) t) a → LocalBits M S₀ g₀ t a) : Result M S₁ g₀ := by
  have r := (execute M S₀).choose_spec.1
  refine R5WLimits.five ((w₀).run read₀ r) scan₀ (rest R names ad k p h F adm c prices)
    ⟨squares R names ad k p h F adm c prices priority keys,fun i j => ?_,fun x => ?_,?_⟩
  · exact (w₀).pairAt read₀ r (R5WChart.empty_pair _ i j) (bare i j)
  · exact (w₀).pairAt read₀ r (R5WChart.paid_pair _ x) (word x)
  exact fun t v u m q a f => (w₀).bits read₀ r t a (lim t v u m q a ((w₀).falling read₀ t a f))

variable {J Y : Type} [LinearOrder J] [LinearOrder Y] {Z : Table (Old V) Unit J Y}

/-- 未证明的物理条件全部保留在原来的表和同一执行上。 -/
theorem stage_laws (v : R5WLimits.Result M S₁ g₀) (b : Remaining S₀ g₀ (R5WChart.last _) Z) :
    (stage R names ad k p h F adm c prices).Laws names h Z F adm := by
  apply (laws R names ad k p h F adm c prices Z).mpr
  have f := (w₀).remaining read₀ (execute M S₀).choose_spec.1 (fun _ => rfl) b
  obtain ⟨fr,⟨cu⟩,fin,size⟩ := registered R names ad k p h F adm c prices
  exact ⟨⟨v.traces,fr,cu,fun x _ => fin x,fun e x y _ _ _ => size e x y,v.main,
    f.move,f.change,f.send,v.special,f.body⟩⟩

theorem stop (v : R5WLimits.Result M S₁ g₀) (b : Remaining S₀ g₀ (R5WChart.last _) Z) :
    let S := S₀
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ¬∃ d, (S.raw S.first).candidate F ↑(zero M.toHeadData) d := by
  dsimp only
  rw [first R names ad k p h F adm c prices]
  exact (stage R names ad k p h F adm c prices).stop names h Z F adm
    (stage_laws R names ad k p h F adm c prices v b)
end
end R5WSelection
