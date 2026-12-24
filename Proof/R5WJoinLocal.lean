import R5WJoinStage
import R5WPricesGraph
import R5WModelReview

/-! 只列出预执行以前可给的数据。价格和极限窗口由局部假设提供。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}

/-- 没有词降列、零名候选或切口结论。解码器与模型固定后再选择实池及键。 -/
structure Request (M : Thin.Model true (n+1) V) (R : RawModel (Tests V))
    (D : Decoder n) (Q : Extra n) (A₀ : Raw (Tests V)) where
  names : BareRun.Named M.toHeadData
  h : letI := numOrder M.toHeadData; KeyDecode.Numbers A₀
  mix : NatPlus.Mixed M.toHeadData A₀
  E : BitTest (good n)
  cert : Certified D E
  d : Num V → Num V
  t : Num V → Num V
  history : Book R M.toHeadData D (checks D Q) d t
  old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d)
  src : R5WBranches.Source R D d
  b : R5WKeys.Checked R D
  sound : R5WPrices.Sound R D
  profile : ∀ i, R5WKeys.Profile R (d i)
  u : Num V → Old V
  ad : Admissible M.toHeadData u
  pool : ∀ i, R5WBlocks.member M.toHeadData R d (u i)
  F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    Tails (Num V) (Old V)
  adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData
  shift : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.shift = (PA.numbers A₀).plus
  I : Type
  [oI : LinearOrder I]
  key : Old V → I
  r : Ranking M.toHeadData
  cmp : R5WPool.Compares M.toHeadData R D d key
  cost : R5WPool.Priced M.toHeadData R r
  best :
    let Z := R5WBlocks.pool R d M.toHeadData key r
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    Best Z F r.rank () u
  A : Type
  B : Type
  C : Type
  K : Type
  [oA : LinearOrder A]
  [oB : LinearOrder B]
  [oC : LinearOrder C]
  [oK : LinearOrder K]
  ord : R5WKeys.TextOrder R M.toHeadData A
  P : R5WKeys.Parts M.toHeadData A B
  s : R5WRender.Scale R ord K
  k : Keys V (WithBot K)
  p : Ranking M.toHeadData
  trim : R5WPrices.Trim ord (R5WPrices.pureZero sound names) C
  top : R5WKeys.Complete R ord P
  read : R5WKeys.Reads R P k
  value : ∀ x i, k.value x i = ↑(s.value (x,.cut i))
  letters : R5WPrices.Letters P trim.alpha
  priority : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y)

attribute [instance] Request.oI Request.oA Request.oB Request.oC Request.oK
namespace Request
variable (X : Request M R D Q A₀)

abbrev rows := selected R X.names X.ad X.k X.p X.h X.F X.adm

theorem audit : R5WPrices.Audit R D X.P X.trim.alpha X.rows :=
  R5WPrices.selectedAudit X.sound X.b X.top X.trim
    (R5WKeys.selectedPhysical R X.names X.ad X.k X.p X.h X.F X.adm X.src X.pool X.cert X.profile)

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}

def Windows (c : R5WPrices.Archive X.audit L) (price : ∀ i, Prices (L i)) :=
  let S := setup R X.names X.ad X.k X.p X.h X.F X.adm c.groups price
  R5WSample.Windows S (execute M S).choose

def Paid := ∃ (G : Fin (n+1) → Type) (_ : ∀ i, LinearOrder (G i))
    (L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)) (c : R5WPrices.Archive X.audit L)
    (price : ∀ i, Prices (L i)), X.Windows c price
end Request
end
end R5WJoin
