import R5ZHZYFrontOpenCell
/-! 以单点初切重建 R5ZHZYLRequest 的实际行。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZHZYFront
open R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WFreeze
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : Decoder n} {E : BitTest (good n)} {Q : Extra n}
  {M : Bare.Ground V} {ℓ : ℕ}

local notation "H₀" => M.toHeadData

open BoundedDef HullTriangle R5WArrivals R5WGoodPart R5WChart
structure Mid (take : Old V → Prop) where
  chosen : Old V → Prop
  read : Def V {old} chosen
  earlier : ∀ x, chosen x → take x
  trace : ∀ b : Old V, ∃ c : Old V, ∀ x, Mem (part V) x b → (Mem (part V) x c ↔ chosen x)

structure Basis (M : Bare.Ground V) (R : RawModel (Tests V))
    (D : Decoder n) (Q : Extra n) (ℓ : ℕ) where
  names : BareRun.Named M.toHeadData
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
  k : Keys V K
  p : Ranking M.toHeadData
  trim : R5WPrices.Trim ord (R5WPrices.pureZero sound names) C
  top : R5WKeys.Complete R ord P
  read : R5WKeys.Reads R P k
  letters : R5WPrices.Letters P trim.alpha
  fall : ∀ i j, i < j → Earlier R (d j) (d i)
  gl : Bare.Global M.toHeadData (ℓ+2)
  pre : Start R names ad k
  costEq : pre.p = R5WCrossSize.rank R names p

attribute [instance] Basis.oI Basis.oA Basis.oB Basis.oC Basis.oK

structure Request (M : Bare.Ground V) (R : RawModel (Tests V))
    (D : Decoder n) (Q : Extra n) (ℓ : ℕ) extends Basis M R D Q ℓ where
  mid : Mid pre.pick

namespace Request
variable (X : Request M R D Q ℓ)

abbrev rows := R5ZHZYScan.trim (R5WFreeze.rows R X.names) X.mid.chosen X.mid.read
abbrev pick := X.pre.pick
abbrev closed := R5WBlocks.pool R X.d H₀ X.key X.r

theorem trim_eq (x : Old V) (i : Num V) : X.rows.active x i ↔
    X.mid.chosen x ∧ (R5WFreeze.rows R X.names).active x i := by
  let T := X.mid.chosen
  let B := R5WFreeze.rows R X.names
  change (R5ZHZYScan.trim B T _).active x i ↔ T x ∧ B.active x i
  letI := numOrder H₀
  by_cases h : T x
  · simp [Rows.active,R5ZHZYScan.trim,h]
  simp only [Rows.active,R5ZHZYScan.trim,h,if_false,false_and,iff_false]
  exact fun q => q.1.not_gt q.2

theorem picked (o : X.rows.Occ) : X.pick o.val.1 :=
  X.mid.earlier _ ((X.trim_eq _ _).mp o.property).1

theorem physical (o : X.rows.Occ) : R5WPrices.Physical R D H₀ o.val.1 :=
  X.pre.old_price
    X.src X.pool X.profile X.cert (X.picked o)

theorem audit : R5WPrices.Audit R D X.P X.trim.alpha X.rows := by
  refine R5WPrices.audited X.sound X.names X.trim X.b X.top ?_ ?_ rfl
  · intro o
    exact X.physical o
  intro o
  have t := (X.trim_eq _ _).mp o.property
  exact (R5WKeys.num_order X.names _ _ R.less).mp t.2.2

theorem raw_bound (a : Label H₀) :
    ∃ b : Old V, ∀ x, (R5WBlocks.pool R X.d H₀ X.key X.r).member x ∨
      (X.pre.raw).member x ∧ (X.pre.raw).name x ≤ a → Mem (part V) x b := by
  obtain ⟨b,nums,bd⟩ := R5ZHZYL.pool_bound R X.gl X.names X.ad (R5WChoose.tag a)
  refine ⟨b,fun x v => ?_⟩
  rcases v with ⟨_,z,_,_,rfl⟩|⟨mem,l⟩
  · exact nums z
  obtain ⟨t,r,s,c⟩ := mem
  rw [X.pre.signed t r _ c] at l
  exact bd t ((lt_next H₀ t).le.trans ((strict_tag H₀).monotone l)) x r s c

theorem active : ActiveTest X.rows := by
  have w : Var {BoundedDef.old} (BoundedDef.old (V := V)) := rfl
  refine ⟨Rows.active_def _ (r := Prod.fst) (i := Prod.snd) (.inl (w.fst _)) (Term.snd _ _),?_⟩
  intro b
  obtain ⟨c,q⟩ := X.mid.trace b
  have d : Bare.Endpoint.Local.Def M.toHeadData {BoundedDef.old} (fun x => Mem (part V) x c) :=
    .mem (.inl rfl) (.const _ (.old c.property))
  refine ⟨_,(d.fst nat).and (Safe.active R X.names),?_⟩
  rintro ⟨x,i⟩ m
  exact (and_congr_left (fun _ => q x (m _ (w.fst _)))).trans (X.trim_eq x i).symm

theorem front : Front.Source M ℓ R D X.audit where
  gl := X.gl
  active := X.active
  len o := (R5WKeys.num_order X.names _ _ R.less).mp
    ((X.trim_eq _ _).mp o.property).2.2
  slots o p w := X.pre.exactSlot p w (X.picked o)
  source o := by
    obtain ⟨p,f,l⟩ := X.pre.loaded (X.pre.present (X.picked o))
    simp only [R5WLetterRows.mother,R5WKeys.lengthAt,R5WFreeze.address_eq R l]
    exact fun _ => X.pre.frame X.src X.pool (X.picked o) l
end Request
end
end R5ZHZYFront
