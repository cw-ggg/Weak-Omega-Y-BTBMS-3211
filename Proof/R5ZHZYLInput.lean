import R5ZHZYL
/-! 从反例列构造实际初表和带名余高字母。预执行见证仍单列。 -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WChoose
open R5WFreeze R5WChart R5WArrivals R5ZHZYCover R5WPrices R5WKeys
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {ℓ : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {A₀ : Raw (Tests V)} {d t : Num V → Num V}
local notation "H₀" => M.toHeadData

/-- 先确定闭母、键、裸表及其大小。只对这一张表要求运行和中切旧窗。 -/
theorem prepare (gl : Bare.Global H₀ (ℓ+2)) (names : BareRun.Named H₀)
    (col : R5WModelReview.Column R H₀ decoder tests d t)
    (h : letI := numOrder H₀; KeyDecode.Numbers A₀) (mix : NatPlus.Mixed H₀ A₀)
    (G : Five H₀ 2) :
    ∃ (K : Type) (_ : LinearOrder K) (u : Num V → Old V) (ad : Admissible H₀ u)
      (keys : Keys V K) (p : Ranking H₀) (S : Setup (events (vacant H₀ 0) G) H₀ 0 K (O H₀)),
      (∀ i, R5WBlocks.member H₀ R d (u i)) ∧ R5WFreeze.Seed R H₀ decoder u ∧
      R5WCrossStep.Matches R names ad ((R5WFreeze.rows R names).bare G) keys S ∧
      S.p = R5WCrossSize.rank R names p ∧
      ∀ g, S.run g → SeenAt S g (middle _) →
      ∃ X : Request M R decoder (R5WCrossJoin.query decoder extra) ℓ,
        X.d = d ∧ X.t = t ∧ X.u = u ∧ X.g = g ∧ HEq X.pre S ∧ HEq X.k keys ∧
        X.rows = R5WChart.trim (R5WFreeze.rows R names) S g ∧ Chosen X := by
  obtain ⟨_,_,src,_,_,I,oI,key,r,cmp,cost,⟨input⟩,_,_,_,_,u,seed,ad,mem,_,D,adm,_,best⟩ :=
    Pool.input R names cert verify col.words col.marks col.earlier h mix
  obtain ⟨checks,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers R names col.book.finalCheck col.words col.earlier
  have sound := R5WPrices.sound decoder R names col.words col.earlier checks (fun i => (more i).2.1)
  obtain ⟨A,l,⟨ord⟩⟩ := R5WKeys.order R names
  obtain ⟨B,oB,P,top⟩ := R5WKeys.parts R names (restrictText ord)
  obtain ⟨K,oK,k,read⟩ := R5WKeys.build R names P
  obtain ⟨C,oC,⟨tr⟩⟩ := R5WPrices.trim (restrictText ord) (pureZero sound names) names (R5WPrices.onto ord)
  obtain ⟨p,e⟩ := R5ZHZYL.catalogue M
  obtain ⟨letters⟩ := R5WPrices.letters R names tr p e top
  let q := R5WCrossSize.rank R names p
  let w := R5WCrossStep.data R names ad ((R5WFreeze.rows R names).bare G) k q
  let S : Setup (events (vacant H₀ 0) G) H₀ 0 K (O H₀) :=
    ⟨G,chart _ G,R5WChart.first _,R5WChart.bottom _,R5WFreeze.slots R names,_,w,q,names,_,h,D,adm⟩
  have ma : R5WCrossStep.Matches R names ad ((R5WFreeze.rows R names).bare G) k S := ⟨rfl,rfl,rfl⟩
  refine ⟨K,oK,u,ad,k,p,S,mem,seed,ma,rfl,?_⟩
  intro g run seen
  let X : Request M R decoder (R5WCrossJoin.query decoder extra) ℓ :=
    ⟨names,_,cert,d,t,col.book,col.words,src,checks,sound,fun i => (more i).2.2.1,u,ad,mem,
      I,key,r,cmp,cost,_,B,C,K,restrictText ord,P,k,p,tr,top,read,letters,col.earlier,gl,G,S,ma,rfl,g,run,seen⟩
  have sz := input.size
  refine ⟨X,rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,rfl,?_⟩
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  exact best.selected sz
end
end R5ZHZYL
