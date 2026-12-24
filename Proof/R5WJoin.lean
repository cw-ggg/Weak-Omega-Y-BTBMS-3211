import R5WJoinModel
import R5WWindows
import R5WGoodPartBare

/-! 先读纯空右切，后对每槽的实际字母定价，最后只读本次付价采样。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WJoin
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze
open R5WGoodPart (Used SmallLetters NoLetters ActiveTest)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
namespace Request
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀)

abbrev pre := bareSetup R X.names X.ad X.k X.p X.h X.F X.adm

def Early := R5WWindows.Ready X.pre (execute M X.pre).choose
  (R5WSample.rightCut (R5WChart.vacant M.toHeadData n))

theorem active (early : X.Early) : ActiveTest X.rows := by
  have need := (R5WWindows.bare R X.names X.ad X.k X.p X.h X.F X.adm X.priority
    (R5WKeys.localKey X.names X.read) early).2.2
  exact R5WGoodPart.active_test R X.names X.ad X.k X.p X.h X.F X.adm need

/-- 对一个实际字母以下的旧码集要求最小元。各槽、各右端各自取界。 -/
def Least (i : Fin (n+1)) := ∀ c, Used X.audit i c → ∀ s : Old V,
  (∀ z, Mem (part V) z s → ∃ d, Used X.audit i d ∧ d ≤ c ∧ X.letters.code d = z) →
  (∃ z, Mem (part V) z s) → ∃ d, Mem (part V) (X.letters.code d) s ∧
    ∀ e, Mem (part V) (X.letters.code e) s → d ≤ e

theorem no_letters (i : Fin (n+1)) (least : X.Least i) : NoLetters X.audit X.letters i := by
  intro v old lt used
  obtain ⟨s,rep⟩ := R5WLimits.value_set old
  have mem (j) : Mem (part V) (X.letters.code (v j)) s := (rep _).mpr ⟨_,rfl⟩
  have bound (j) : v j ≤ v R.zero := by
    rcases (R5WBlocks.zero_le R j).eq_or_lt with f|f
    · exact (congrArg v f).ge
    exact (lt _ _ ((R5WKeys.num_order X.names _ _ R.less).mpr f)).le
  obtain ⟨d,m,low⟩ := least _ (used R.zero) s (fun z h => by
    obtain ⟨j,rfl⟩ := (rep z).mp h
    exact ⟨v j,used j,bound j,rfl⟩) ⟨_,mem R.zero⟩
  obtain ⟨j,q⟩ := (rep _).mp m
  obtain rfl := X.letters.inj q
  exact (lt j (R.S j) ((R5WKeys.num_order X.names _ _ R.less).mpr
    ((R5WBlocks.lt_next R).mpr le_rfl))).not_ge (low _ (mem _))

/-- 在定价以前，仅允许首表已选项及闭池最优母列为各字母的孩子付款。 -/
def Decomposition (i : Fin (n+1)) :=
  let Z := X.pre.raw X.pre.first
  let T := R5WBlocks.pool R X.d M.toHeadData X.key X.r
  let picked := X.pre.picked (view V (execute M X.pre).choose) X.pre.first
  ∃ B : R5WGoodPart.Blocks M.toHeadData Z T (Used X.audit i) X.letters.code,
    R5WGoodPart.Payments B (Set.range X.u) picked

def Slot (i : Fin (n+1)) :=
  (SmallLetters X.audit X.letters i ∧ X.Least i) ∨ X.Decomposition i

theorem slot (i : Fin (n+1)) (s : X.Slot i) :
    SmallLetters X.audit X.letters i ∧ NoLetters X.audit X.letters i := by
  rcases s with ⟨b,m⟩|⟨B,pay⟩
  · exact ⟨b,X.no_letters i m⟩
  have bound := R5WGoodPart.raw_bound R X.names X.ad X.k X.p X.h X.F X.adm X.d X.key X.r
  refine ⟨B.bound pay X.names bound,?_⟩
  have ph := preliminary R X.names X.ad X.k X.p X.h X.F X.adm X.priority
    (R5WKeys.localKey X.names X.read)
  have opt := R5WGoodPart.optimal X.pre (execute M X.pre).choose_spec.1 ph
    (rank R X.names X.p).sizeFirst
  intro v ad lt valid
  refine B.stop pay X.names X.h X.letters.inj ad valid X.F X.adm ?_ opt (fun {_ _} l => lt _ _ l)
  rintro x ⟨j,rfl⟩
  have best := X.best
  have cost := X.r.sizeFirst
  have h := X.h
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  exact best.selected cost j

/-- 同一次预执行，各槽可独立采用不同的局部条件。 -/
structure First : Prop where
  early : X.Early
  slots : ∀ i, X.Slot i

structure PriceData where
  G : Fin (n+1) → Type
  [order : ∀ i, LinearOrder (G i)]
  L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)
  archive : R5WPrices.Archive X.audit L
  code : archive.letters = X.letters
  price : ∀ i, Prices (L i)

attribute [instance] PriceData.order

/-- 同一字母编码同时给所有槽的价格和覆盖。 -/
theorem priced (f : X.First) : Nonempty X.PriceData := by
  obtain ⟨G,o,L,c,e,⟨p⟩⟩ := R5WGoodPart.archive X.audit X.letters X.h
    (X.active f.early) (fun i => (X.slot i (f.slots i)).1) (fun i => (X.slot i (f.slots i)).2)
  exact ⟨G,L,c,e,p⟩

def Late (p : X.PriceData) :=
  let S := setup R X.names X.ad X.k X.p X.h X.F X.adm p.archive.groups p.price
  R5WWindows.Paid S (execute M S).choose

theorem paid (early : X.Early) (p : X.PriceData) (late : X.Late p) : X.Paid :=
  ⟨_,p.order,p.L,p.archive,p.price,(R5WWindows.joint R X.names X.ad X.k X.p X.h X.F X.adm
    p.archive p.price X.priority X.read early late).2.1⟩

/-- 允许选一种旧码表示。后期只检查由前三项给出的那一次实际执行。 -/
def Inputs := ∃ b : R5WPrices.Letters X.P X.trim.alpha,
  let Y := { X with letters := b }
  ∃ f : Y.First, Y.Late (Y.priced f).some

theorem resolve (h : X.Inputs) : X.Paid := by
  obtain ⟨b,f,l⟩ := h
  exact ({ X with letters := b } : Request M R D Q A₀).paid f.early _ l
end Request

def Inputs (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D Q R.toRaw), X.Inputs

theorem Inputs.localData (h : Inputs D Q) : Local D Q := by
  intro U V M _ R X
  letI := numOrder M.toHeadData
  exact X.resolve (h V M R X)

theorem iso_inputs (data : ∀ b, ∃ n, b ≤ n ∧ ∃ (D : Decoder n) (E : BitTest (good n)) (Q : Extra n),
    Certified D E ∧ D.Linear ∧ Verified D (checks D Q) ∧ Inputs D Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply iso
  intro b
  obtain ⟨n,l,D,E,Q,c,lin,ver,r⟩ := data b
  exact ⟨n,l,D,E,Q,c,lin,ver,r.localData⟩

theorem cofinal_inputs (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : Extra n, Inputs (program n Q) Q) :
    Nonempty (R5Local.belowF ≃r Before) := by
  apply cofinal
  intro b
  obtain ⟨n,l,Q,r⟩ := data b
  exact ⟨n,l,Q,r.localData⟩
end
end R5WJoin
