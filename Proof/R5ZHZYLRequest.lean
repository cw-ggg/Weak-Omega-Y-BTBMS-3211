import R5ZHZYLRows
/-! 跨层前表。仅在所给的预执行上工作，不调用三域的 execute。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZHZYL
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
section
variable (R)
theorem pool_bound {k : ℕ} (gl : Bare.Global M.toHeadData (k+2)) (names : BareRun.Named M.toHeadData) {u : Num V → Old V}
    (ad : Admissible M.toHeadData u) (a : O M.toHeadData) :
    ∃ b : Old V, (∀ i, Mem (part V) (OldInduction.old M.toHeadData i) b) ∧
      ∀ t, t ≤ a → ∀ x r, (R5WCrossStep.origin R names ad).source t r → R5WCrossStep.Child R M.toHeadData t r x → Mem (part V) x b := by
  let H := M.toHeadData
  have ctx' := ((boxes gl names (ords H)).extend (nums H)).extend (nums H)
  let T := (O H × Num V) × Num V
  let Q := fun z : T × Old V => Packed R z.1.1.1 z.1.1.2 z.1.2 z.2
  have t : Term {mark} (mark (H := H)) := .inl rfl
  have q : Def V (up (up (up {mark} nat) nat) old) Q :=
    packed_def R names (a := fun z : T × Old V => z.1.1.1) (i := fun z => z.1.1.2)
      (y := fun z => z.1.2) (x := Prod.snd) (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _)
        ((Term.snd _ _).fst _) (Term.snd _ _)
  obtain ⟨d,f⟩ := Image.double H.model (obj H (next H a)) (NatPlus.wObj H)
  obtain ⟨s,h⟩ := PairLex.unionSet H.model d
  obtain ⟨c,g⟩ := ctx'.collect s Q q
  obtain ⟨v,w⟩ := Image.double H.model (NatPlus.wObj H) c
  obtain ⟨b,k⟩ := PairLex.unionSet H.model v
  have natB (i) : Mem (part V) (OldInduction.old H i) b := (k _).mpr ⟨_,(w _).mpr (.inl rfl),NatPlus.mem H i⟩
  have natS (i) : Mem (part V) (OldInduction.old H i) s := (h _).mpr ⟨_,(f _).mpr (.inr rfl),NatPlus.mem H i⟩
  refine ⟨b,natB,?_⟩
  rintro t' l x r src ⟨z,y,_,⟨_,_,rfl⟩|⟨pos,j,m,rfl⟩⟩
  · exact natB _
  obtain ⟨_,p,issue,dom,i,atR⟩ := src.resolve_left fun e => pos.ne' e.1
  have box : Box (up (up {mark (H := H)} nat) nat) s ((t',i),y) := by
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f',e⟩,rfl⟩⟩,rfl⟩)
    · exact natS y
    · exact natS i
    obtain rfl : f' = mark := e
    exact (h (obj H t')).mpr ⟨_,(f _).mpr (.inl rfl),(lt_iff H _ _).mp ((lt_next_iff H _ _).mpr l)⟩
  have hit : Q (((t',i),y),pack H t' r y (put H j (phys R z) t')) := ⟨_,issue,dom,_,atR,_,_,m,rfl⟩
  obtain ⟨x,mx,px⟩ := g _ box ⟨_,hit⟩
  have eq : x = pack H t' r y (put H j (phys R z) t') := packed_unique R px hit
  exact (k _).mpr ⟨_,(w _).mpr (.inr rfl),eq ▸ mx⟩
end
structure Request (M : Bare.Ground V) (R : RawModel (Tests V))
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
  G : Five M.toHeadData 2
  pre : Setup (events (vacant M.toHeadData 0) G) M.toHeadData 0 K (O M.toHeadData)
  mat : R5WCrossStep.Matches R names ad ((R5WFreeze.rows R names).bare G) k pre
  costEq : pre.p = R5WCrossSize.rank R names p
  g : U
  run : pre.run g
  seen : SeenAt pre g (middle _)

attribute [instance] Request.oI Request.oA Request.oB Request.oC Request.oK
namespace Request
variable (X : Request M R D Q ℓ)


abbrev rows := R5WChart.trim (R5WFreeze.rows R X.names) X.pre X.g
abbrev pick := X.pre.picked (view V X.g) X.pre.first
abbrev closed := R5WBlocks.pool R X.d H₀ X.key X.r
abbrev scan := (R5WFreeze.rows R X.names).bare X.G

theorem ph : R5WFreeze.Physical R X.scan where
  first x _ _ l _ a := by
    refine Eq.trans ?_ (R5WFreeze.init R X.names l a)
    let scan := X.scan
    letI := numOrder M.toHeadData
    have w (i) := (scan.slot (R5WChart.first _) x i).trans
      ((and_congr Iff.rfl (R5WChart.first_due _ _)).trans lt_min_iff.symm)
    exact le_antisymm (le_of_not_gt fun l => ((w _).mp l).false) (le_of_not_gt fun l => ((w _).mpr l).false)

theorem picked (o : X.rows.Occ) : X.pick o.val.1 := by
  have pick := ((trim_iff (R5WFreeze.rows R X.names) X.pre X.g _ _).mp o.property).1
  have l : X.pre.first < R5WChart.middle _ := by
    rw [X.mat.first]; exact by_row _ (by simp [R5WChart.row,R5WChart.middle,R5WChart.first,R5WChart.single,R5WChart.site])
  exact (X.pre.inter X.run _ ⟨⟨_,l⟩⟩ _).mp (R5WChanges.present X.run pick) _ l

theorem physical (o : X.rows.Occ) : R5WPrices.Physical R D H₀ o.val.1 :=
  R5WCrossStep.old_price X.mat X.ph X.run
    X.src X.pool X.profile X.cert (X.picked o)

theorem audit : R5WPrices.Audit R D X.P X.trim.alpha X.rows := by
  refine R5WPrices.audited X.sound X.names X.trim X.b X.top ?_ ?_ rfl
  · intro o
    exact X.physical o
  intro o
  have t := (R5WChart.trim_iff (R5WFreeze.rows R X.names) X.pre X.g _ _).mp o.property
  exact (R5WKeys.num_order X.names _ _ R.less).mp t.2.2

theorem raw_bound (a : Label H₀) :
    ∃ b : Old V, ∀ x, (R5WBlocks.pool R X.d H₀ X.key X.r).member x ∨
      (X.pre.raw X.pre.first).member x ∧ (X.pre.raw X.pre.first).name x ≤ a → Mem (part V) x b := by
  obtain ⟨b,nums,bd⟩ := pool_bound R X.gl X.names X.ad (R5WChoose.tag a)
  refine ⟨b,fun x v => ?_⟩
  rcases v with ⟨_,z,_,_,rfl⟩|⟨mem,l⟩
  · exact nums z
  rw [X.mat.table] at mem
  obtain ⟨t,r,s,c⟩ := mem
  rw [R5WCrossStep.signed X.mat X.ph t r _ c] at l
  exact bd t ((lt_next H₀ t).le.trans ((strict_tag H₀).monotone l)) x r s c

theorem active : ActiveTest X.rows := by
  have w : Var {BoundedDef.old} (BoundedDef.old (V := V)) := rfl
  refine ⟨Rows.active_def _ (r := Prod.fst) (i := Prod.snd) (.inl (w.fst _)) (Term.snd _ _),?_⟩
  intro b
  obtain ⟨c,q⟩ := X.seen b
  have d : Bare.Endpoint.Local.Def M.toHeadData {BoundedDef.old} (fun x => Mem (part V) x c) :=
    .mem (.inl rfl) (.const _ (.old c.property))
  refine ⟨_,(d.fst nat).and (Safe.active R X.names),?_⟩
  rintro ⟨x,i⟩ m
  exact (and_congr_left (fun _ => q x (m _ (w.fst _)))).trans (trim_iff (R5WFreeze.rows R X.names) X.pre X.g x i).symm

theorem front : Front.Source M ℓ R D X.audit where
  gl := X.gl
  active := X.active
  len o := (R5WKeys.num_order X.names _ _ R.less).mp
    ((trim_iff (R5WFreeze.rows R X.names) X.pre X.g _ _).mp o.property).2.2
  slots o p w := R5WCrossStep.exactSlot X.mat X.ph X.run p w (X.picked o)
  source o := by
    obtain ⟨p,f,l⟩ := R5WCrossStep.loaded X.mat X.ph (R5WChanges.present X.run (X.picked o))
    simp only [R5WLetterRows.mother,R5WKeys.lengthAt,R5WFreeze.address_eq R l]
    exact fun _ => R5WCrossStep.frame X.mat X.ph X.run X.src X.pool (X.picked o) l
end Request
end
end R5ZHZYL
