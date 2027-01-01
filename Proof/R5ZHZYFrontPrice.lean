import R5ZHZYFrontActual
/-! 从反例列构造实际初表和带名余高字母。初切直接取单点方程的值。 -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace R5ZHZYFront
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WChoose
open R5WFreeze R5WChart R5WArrivals R5ZHZYCover R5WPrices R5WKeys
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {ℓ : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d t : Num V → Num V}
local notation "H₀" => M.toHeadData

abbrev Base (M : Bare.Ground V) (R : RawModel (Tests V)) (ℓ : ℕ) :=
  Basis M R decoder (R5WCrossJoin.query decoder extra) ℓ

def Chosen (X : Base M R ℓ) :=
  let T := R5WBlocks.pool R X.d H₀ X.key X.r
  let h₁ := X.pre.h; let J := X.pre.D
  let u := X.u
  letI := numOrder H₀
  letI := numBot (H := H₀) h₁
  ∀ i, T.selected J (u i)

/-- 使用同一反例列的真实下降和验史。 -/
theorem prepare (gl : Bare.Global H₀ (ℓ+2)) (names : BareRun.Named H₀)
    (col : R5WModelReview.Column R H₀ decoder tests d t)
    (h : let A := R.toRaw; letI := numOrder H₀; KeyDecode.Numbers A) (mix : NatPlus.Mixed H₀ R.toRaw) :
    ∃ X : Base M R ℓ, X.d = d ∧ X.t = t ∧ X.names = names ∧ Chosen X ∧
      Bare.Endpoint.Local.Eval H₀ {old} mark X.p.code ∧
      R5WFreeze.Seed R H₀ decoder X.u ∧
      (let h₁ := X.pre.h; let J := X.pre.D; let A := R.toRaw; letI := numOrder H₀; letI := numBot (H := H₀) h₁;
       J.shift = (PA.numbers A).plus) := by
  obtain ⟨_,_,src,_,_,I,oI,key,r,cmp,cost,⟨input⟩,_,_,_,_,u,seed,ad,mem,_,D,adm,shift,best⟩ :=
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
  let S : Start R names ad k := ⟨h,D,adm,q⟩
  let X : Base M R ℓ :=
    ⟨names,_,cert,d,t,col.book,col.words,src,checks,sound,fun i => (more i).2.2.1,u,ad,mem,
      I,key,r,cmp,cost,_,B,C,K,restrictText ord,P,k,p,tr,top,read,letters,col.earlier,gl,S,rfl⟩
  have sz := input.size
  refine ⟨X,rfl,rfl,rfl,?_,e,seed,shift⟩
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  exact best.selected sz

open R5ZHZYL (Coordinates Prices collapse prices_of_coordinate)
open R5ZHZYCover.Price (Digits Quota)
variable {m b : ℕ} (X : Request M R decoder (R5WCrossJoin.query decoder extra) ℓ)

theorem bits (ok : ∀ j, (R5ZHZYScr.screen m b).pass (Tests V) (X.d j)) (o : X.rows.Occ) :
    Nonempty (Digits R H₀ m b o.val.1 (R.S o.val.2)) := by
  obtain ⟨z,f,l⟩ := X.pre.loaded (X.pre.present (X.picked o))
  obtain ⟨v,j,s,_,ls,att,_⟩ := X.pre.layer_of X.src X.pool (X.picked o) l
  have row := R5ZHZYScr.loaded l (ok j) ⟨s,ls,att⟩ v.2.1
  exact R5ZHZYScr.digits row ((R5WBlocks.next R).mpr (X.front.len o))

theorem coordinates (chosen : Chosen X.toBasis) :
    ∃ pi, Coordinates (M := M) X.audit pi := by
  obtain ⟨W,pay⟩ := Order.actual 1 X
  refine collapse X.audit X.letters X.gl X.pre.h X.active W pay X.raw_bound X.pre.D X.pre.adm ?_ X.pre.protect
  rintro _ ⟨i,rfl⟩;exact chosen i

theorem quota (ok : ∀ j, (R5ZHZYScr.screen m b).pass (Tests V) (X.d j)) :
    Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) m b :=
  Price.quota X.sound X.names X.top X.trim X.physical X.front.len (bits X ok)

theorem prices (chosen : Chosen X.toBasis)
    (ok : ∀ j, (R5ZHZYScr.screen m b).pass (Tests V) (X.d j)) :
    ∃ pi, Prices (M := M) X.audit (quota X ok) pi := by
  obtain ⟨pi,c⟩ := coordinates X chosen
  exact ⟨pi,prices_of_coordinate X.audit (quota X ok) c⟩
end
end R5ZHZYFront
