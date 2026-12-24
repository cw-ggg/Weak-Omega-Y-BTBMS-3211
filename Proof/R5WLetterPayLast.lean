import R5WLetterPay
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WLetterPay
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra Parent)
open R5WLetterRows (Frame height)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x f y : Old V} {z w i j k v p : Num V}
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "g₀" => Classical.choose (execute M X.pre)
local notation "pick₀" => X.pre.picked (view V g₀) X.pre.first
local notation "match₀" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph₀" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
open R5WBlocks (zero_le next lt_next shift_strict)

/-- 各层末列的费用相同，不需要层与层之间数码的次序。 -/
theorem last_charge {s : Num V} (endAt : len R (layer R s) = R.S (R.right s)) :
    charge R s = R.one := by
  have e : remaining.count R (R.right s) (R.right s) = R.zero := by
    apply le_antisymm _ (zero_le R _)
    apply le_of_not_gt
    intro lt
    obtain ⟨a,l,h,_⟩ := remaining.choose_index R lt
    simp [R5WBlocks.Scan.sees,remaining,R.left_pair,R.right_pair] at h
    exact l.not_ge h
  rw [charge,endAt,remaining.step,e,if_pos];rfl
  simp [R5WBlocks.Scan.sees,remaining,R.left_pair,R.right_pair]

/-- 在任意层，末列由属主所属的实际闭母支付。比较见证是母的第一个正偏移。 -/
theorem larger_last (pick : pick₀ x) (l : Load R H₀ x z f) {s : Num V}
    (endAt : len R (layer R s) = R.S (R.right s)) : Larger X s := by
  obtain ⟨i,t,_,e,an,_⟩ := source X pick l
  have at1 (a) : add R a R.one = R.S a := by
    unfold R5WInternal.add
    rw [RawModel.one,PA.Arithmetic.add_step,PA.Arithmetic.add_zero]
  have lt : col R t < R.S (col R t) := (lt_next R).mpr le_rfl
  have le := (next R).mpr an.1
  have bound := le.trans_lt an.2.1
  have span' : Span R t (R.S (col R t)) := by
    intro j hj lo
    exact an.2.2.2 j ((lt_next R).mpr (((lt_next R).mp hj).trans le)) lo
  obtain ⟨k,h,eq,a⟩ := R5WTerminal.inside R lt bound span'
  obtain rfl : k = R.one := (shift_strict R _).injective (eq.trans (at1 _).symm)
  refine ⟨i,t,e,⟨R.one,h,(lt_next R).mpr le_rfl,a,?_,.inl ?_⟩,?_⟩
  · intro j low high
    exact (high.not_ge ((lt_next R).mp low)).elim
  · intro mem
    have low := mem.1
    rw [at1,endAt] at low
    exact lt_irrefl _ low
  have q := charge_strict R (base R t) lt bound
  have eq : site R (word R t) (base R t) (col R t) = loc R t := by
    unfold site R5WBranches.word R5WBranches.base R5WBranches.col R5WPool.layer R5WPool.bottom;rw [R.pair_unpair,R.pair_unpair]
  rw [eq] at q
  rw [last_charge endAt]
  refine lt_of_le_of_lt ((next R).mpr ?_) q
  simp only [charge,layer,site,R.left_pair,R.right_pair]
  refine (zero_le R _).trans_lt (remaining.strict R ?_ bound)
  simp [R5WBlocks.Scan.sees,remaining,R.left_pair,R.right_pair]

open R5WLetterRows (Data Located Root Store input dataAt finger mother)
open R5WGoodPart (Used Blocks Payments)
variable (u : Fin (n+1)) (B : Data X u)

def Ends := ∀ c, Used X.audit u c → ∃ o k v, Represents X u B c o k v ∧
    let z := mother H₀ R o.val.1
    let t := finger X u o.val.1 o.val.2 k
    ∀ j, Root R z t (num H₀ (n-u.val)) j →
      R5WBlocks.Closed R (height R z t) j ∧ len R (height R z t) = R.S j

/-- 无扫描根或只有末列一个闭根的实际字母，不需给出任何支付来源。 -/
theorem checks_last (h : Ends X u B) : Checks X u B := by
  intro c hc
  obtain ⟨o,k,v,r,roots⟩ := h c hc
  refine ⟨o,k,v,r,?_⟩
  intro j root
  obtain ⟨cl,en⟩ := roots j root
  obtain ⟨_,ld⟩ := (R5WLetterRows.source X o).1
  refine ⟨cl,larger_last X (R5WLetterRows.picked X o) ld ?_⟩
  rw [layer,site,R.left_pair,R.left_pair,R.right_pair];exact en

theorem payments_last (located : Located X u B)
    (G : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code)
    (tag : G.tag = B.tag) (length : G.len = B.len) (kid : G.kid = B.kid)
    (h : Ends X u B) : Payments G (Set.range X.u) pick₀ :=
  (payments_iff X u B located G tag length kid).mpr (checks_last X u B h)
end
end R5WLetterPay
