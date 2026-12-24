import R5WCrossJoinJoint
import R5WLateActual

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WReselect
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}

local notation "H₀" => M.toHeadData

/-- 闭列与零名列由同一次选择给出。请求保留生成它们的源词、种子与全套检查。 -/
structure Request (M : Thin.Model true (n+1) V) (R : RawModel (Tests V))
    (D : Decoder n) (Q : Extra n) (A₀ : Raw (Tests V)) where
  names : BareRun.Named M.toHeadData
  h : letI := numOrder M.toHeadData; KeyDecode.Numbers A₀
  mix : NatPlus.Mixed M.toHeadData A₀
  E : BitTest (good n)
  cert : Certified D E
  d : Num V → Num V
  t : Num V → Num V
  history : Book R M.toHeadData D (R5WJoin.checks D Q) d t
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
  cost : R5WCrossSize.Priced R M.toHeadData r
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
  priority : OnSquares M (fun x y => (R5WCrossSize.rank R names p).rank x ≤ (R5WCrossSize.rank R names p).rank y)

  fall : ∀ i j, i < j → Earlier R (d j) (d i)
  seed : Seed R M.toHeadData D u
  chosen : R5WCrossSize.Chosen R names ad k p h F adm d key r

attribute [instance] Request.oI Request.oA Request.oB Request.oC Request.oK
namespace Request
variable (X : Request M R D Q A₀)


abbrev costOpen := R5WCrossSize.rank R X.names X.p
abbrev pre := R5WCrossStep.bareSetup R X.names X.ad X.k X.costOpen X.h X.F X.adm
abbrev rows := R5WCrossStep.selected R X.names X.ad X.k X.costOpen X.h X.F X.adm
abbrev pick := X.pre.picked (view V (execute M X.pre).choose) X.pre.first
abbrev closed := R5WBlocks.pool R X.d H₀ X.key X.r
abbrev mat := R5WCrossStep.bareMatch R X.names X.ad X.k X.costOpen X.h X.F X.adm

theorem picked (o : X.rows.Occ) : X.pick o.val.1 :=
  R5WCrossStep.sender R X.names X.ad X.k X.costOpen X.h X.F X.adm o

theorem physical (o : X.rows.Occ) : R5WPrices.Physical R D H₀ o.val.1 :=
  R5WCrossStep.old_price X.mat (R5WKeys.barePhysical R X.names) (execute M X.pre).choose_spec.1
    X.src X.pool X.profile X.cert (X.picked o)

theorem audit : R5WPrices.Audit R D X.P X.trim.alpha X.rows := by
  refine R5WPrices.audited X.sound X.names X.trim X.b X.top ?_ ?_ rfl
  · intro o
    exact X.physical o
  intro o
  have t := (R5WChart.trim_iff (R5WFreeze.rows R X.names) X.pre (execute M X.pre).choose _ _).mp o.property
  exact (R5WKeys.num_order X.names _ _ R.less).mp t.2.2

theorem raw_bound (a : Label H₀) :
    ∃ b : Old V, ∀ x, (R5WBlocks.pool R X.d H₀ X.key X.r).member x ∨
      (X.pre.raw X.pre.first).member x ∧ (X.pre.raw X.pre.first).name x ≤ a → Mem (part V) x b := by
  obtain ⟨b,nums,bd⟩ := R5WCrossStep.pool_bound R X.names X.ad (R5WChoose.tag a)
  refine ⟨b,fun x v => ?_⟩
  rcases v with ⟨_,z,_,_,rfl⟩|⟨⟨t,r,s,c⟩,l⟩
  · exact nums z
  rw [R5WCrossStep.signed X.mat (R5WKeys.barePhysical R X.names) t r _ c] at l
  exact bd t ((lt_next H₀ t).le.trans ((strict_tag H₀).monotone l)) x r s c

end Request

/-- 固定一次程序检查，旧词列、最早历史和模型全都保持不变。 -/
theorem request (names : BareRun.Named H₀) (cert : Certified D E)
    (v : Verified D (R5WJoin.checks D Q)) {d t : Num V → Num V}
    (book : Book R H₀ D (R5WJoin.checks D Q) d t)
    (old : Admissible H₀ (OldInduction.old H₀ ∘ d)) (ok : ∀ i, Marked R D (d i))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder H₀; KeyDecode.Numbers A₀) (mix : NatPlus.Mixed H₀ A₀) :
    ∃ X : Request M R D Q A₀, X.d = d ∧ X.t = t ∧ X.E = E := by
  obtain ⟨j,bk,src,b,I,o,key,r,cmp,cost,u,ad,pool,seed,F,adm,p,priority,both⟩ :=
    R5WCrossSize.first R names h cert v old ok fall mix
  obtain rfl := R5WJoin.same_history book bk
  obtain ⟨_,sound,profile⟩ := R5WJoin.checked names book old fall
  obtain ⟨A,B,C,K,lA,lB,lC,lK,ord,P,s,k,_,trim,top,read,value,_,⟨letters⟩,_⟩ :=
    R5WRender.priced R M names sound
  have w := both k top read
  exact ⟨⟨names,h,mix,E,cert,d,_,book,old,src,b,sound,profile,u,ad,pool,F,adm,w.1,
    I,key,r,cmp,cost,A,B,C,K,ord,P,s,k,p,trim,top,read,value,letters,priority,fall,seed,w⟩,rfl,rfl,rfl⟩
end
end R5WReselect
