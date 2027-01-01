import R5ZHZYCoverGround
/-! 旧名取最小码，构造实闭池与跨层权重。沿用 R5WDescentFusion、R5WPoolRank、
R5WPool、R5WCrossSizeFirst 中仅依赖旧部的构造。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5ZHZYCover.Pool
open R5WInternal R5WCode R5WBlocks R5WPool R5WSeed OneY.PairPTO.ACA Second Function
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R4Forest R5WHistory R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical BoundedDef HullTriangle
variable {U : Type} {V : Nat → U → U → Prop} {M : Bare.Ground V}
  {m : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {d : Num V → Num V} {A : Raw (Tests V)}

theorem ranking (M : Bare.Ground V)
    {size : Old V → O M.toHeadData} (sm : Eval V {old} mark size) :
    ∃ p : Ranking M.toHeadData, p.size = size := by
  let H := M.toHeadData
  have catalog (r : Old V) : Def V {mark} (fun a => HullCatalog.Value H a r) :=
    HullCatalog.value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const r.val)
  choose c good low using fun r => least_ord (catalog r) (HullCatalog.all_covered H M.vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term {old} (old (V := V)) := .inl rfl
  have u : Def V Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    HullCatalog.value_def (Term.snd _ _) (t.fst _)
  have q : Def V Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd _ _))).imp
      (HullCatalog.value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  refine ⟨⟨size,c,sm,(u.and q).congr ?_,inj⟩,rfl⟩
  rintro ⟨r,a⟩
  dsimp only
  exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low r a lt v)
    (le_of_not_gt fun lt => l _ lt (good r)),by rintro rfl; exact ⟨good r,low r⟩⟩

variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

theorem prices (M : Bare.Ground V) (names : BareRun.Named M.toHeadData) :
    ∃ p, Priced M.toHeadData R p := by
  let H := M.toHeadData
  have init : Eval V {old} mark (fun _ : Old V => zero H) :=
    eq_mark (x := fun _ => zero H) (y := Prod.snd) (Term.const _) (Term.snd _ _)
  obtain ⟨q,_⟩ := Pool.ranking M init
  have g := run_graph R names (charge_pr.comp loc_pr)
  refine ⟨⟨_,_,patch_eval g init,patch_eval (run_graph R names Raw.PR.id) (high_eval q),
    patch_injective q⟩,fun i => ⟨patch_at (H := H) (fun z => charge R (loc R z)) (fun _ => zero H) i,patch_at id (high q) i⟩⟩

theorem build (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (w : ∀ i, Decreasing R D (d i))
    (a : ∀ i, (R5WPool.extra D).check R (d i)) : Built R M.toHeadData D d := by
  let H := M.toHeadData
  obtain ⟨K,o,key,q⟩ := key_exists H R D d (fun i => (ok i).2.1) (fun i => (a i).1)
  obtain ⟨p,e⟩ := Pool.prices R M names
  have cmp := outer_realized H R D d q (fun i => (a i).2)
  obtain ⟨F,l,r⟩ := forest R d (pool R d H key p) names c ok w cmp
  obtain ⟨lt⟩ := test_closed R d names (numeric_less H R D d q)
  obtain ⟨le⟩ := test_closed R d names (numeric_priority R d names e)
  obtain ⟨all⟩ := addresses H R d names
  refine ⟨K,o,key,p,q,e,⟨all,lt,le,p.sizeFirst,F,?_⟩,l,r⟩
  intro i j t
  rw [r]
  rw [l] at t
  exact cover H R d i j ((congrFun (congrFun R.less j) _).mp ((num_lt names _ _).mpr t))

theorem verified_input (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (checks D Q))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) :
    ∃ h, Book R M.toHeadData D (checks D Q) d h ∧ Built R M.toHeadData D d := by
  obtain ⟨h,b⟩ := histories R names c v old ok
  exact ⟨h,b,Pool.build R names c ok (fun i => (b.finalCheck i).1.1.2) (fun i => (b.finalCheck i).2.2.1)⟩

open R5WBranches R5WCrossSize

theorem input (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (R5WFreeze.checks D Q))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → R5WInternal.Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (R5WFreeze.checks D Q) d t ∧ Source R D d ∧ R5WMixed.RowLaws R D d ∧
      (∀ i, (R5WChanges.extra D Q).check R (d i)) ∧
      ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (p : Ranking H),
        Compares H R D d key ∧ R5WCrossSize.Priced R H p ∧ Nonempty (Input H D d (pool R d H key p) p) ∧
        ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), R5WFreeze.Front R H D d k ∧
          ∃ u, R5WFreeze.Seed R H D u ∧ Admissible H u ∧ (∀ i, member H R d (u i)) ∧
            Nonempty (R5WRead.Rule V (fun x y => Ticket R H u y ∧ k y < k x)) ∧
            (let C := pool R d H key p
             letI := numOrder H
             letI := numBot (H := H) h
             ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
               tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u) := by
  let H := M.toHeadData
  obtain ⟨t,b,L,o,key,q,a,b₀,I,_⟩ := Pool.verified_input R names c v old ok
  obtain ⟨p,price,_⟩ := reprice R names b₀
  obtain ⟨J⟩ := rerank R names price I
  obtain ⟨src,sound,more⟩ := R5WMixed.source R ok b
  have law := R5WMixedRows.laws R names src b old fall (fun i => (more i).1)
  have desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i) := by
    intro i j ij
    exact (c.edge R ((marked c R _).mpr (ok j)) ((marked c R _).mpr (ok i))).mpr
      (fall _ _ ((congrFun (congrFun R.less _ ) _).mp ((num_lt names _ _).mpr ij)))
  obtain ⟨F,u,adm,sh,best,bad⟩ := Closed.first_bad names h mix old desc J
  have mem : ∀ i, member H R d (u i) := by
    letI := numOrder H
    letI := numBot (H := H) h
    exact fun i => (best.valid.2.1 i).1
  have ad : Admissible H u := by
    letI := numOrder H
    letI := numBot (H := H) h
    rw [← adm];exact best.valid.1
  obtain ⟨K,r,k,ord⟩ := R5WMixed.keys R H sound
  have front := R5WFreeze.front_spec R ord
  have cmp := R5WMixed.comparison R src a ord u q law
  obtain ⟨B⟩ := R5WCrossSize.children R names src a price b₀ mem (issue_posts R _ _ _) cmp
  obtain ⟨y,read,ticket,lt⟩ := bad _ B
  refine ⟨t,b,src,law,fun i => (more i).2,L,o,key,p,a,price,⟨J⟩,_,_,_,front,u,?_,ad,mem,
    R5WFreeze.front_rule R names old ad src mem front,F,adm,sh,best⟩
  have tickets : ∀ i, Ticket R H u (y i) := fun i => ((ticket i).1).resolve_right id
  refine ⟨y,read,tickets,?_⟩
  intro i j l
  obtain ⟨x,ex,hx⟩ := R5WMixed.ticket R src mem (tickets j)
  obtain ⟨z,ez,hz⟩ := R5WMixed.ticket R src mem (tickets i)
  refine ⟨x,z,ex,ez,(ord _ _ hx hz).mp ?_⟩
  rw [← ex,← ez]
  exact lt l
end R5ZHZYCover.Pool
