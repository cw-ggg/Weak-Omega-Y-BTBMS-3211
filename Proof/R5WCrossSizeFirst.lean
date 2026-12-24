import R5WCrossSizeRank
import R5WFreezeAudit

/-! 只替换价格图、重新选母列，旧键和孩子数组原样复用。 -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace R5WCrossSize
open R5WInternal R5WCode R5WBlocks R5WPool R5WBranches R5WSeed OneY.PairPTO.ACA Second Function
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R4Forest R5WHistory R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K L : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m n : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {d : Num V → Num V} {p q : Ranking H} {u : Num V → Old V} {A : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] {key : Old V → L} {k : Old V → K}

omit [LinearOrder K] in
theorem rerank (names : BareRun.Named H) (a : Priced R H p)
    (I : Input H D d (pool R d H key q) q) : Nonempty (Input H D d (pool R d H key p) p) := by
  obtain ⟨o⟩ := on_numbers R names a (P := member H R d) (by
    rintro _ ⟨_,z,_,_,h⟩;exact ⟨_,h⟩)
  exact ⟨⟨I.allRoots,I.less,o,p.sizeFirst,I.forest,I.cover⟩⟩

omit [LinearOrder K] in
theorem children {S : Type} (names : BareRun.Named H) (s : Source R D d)
    (a : Compares H R D d key) (b : Priced R H p) (b₀ : R5WPool.Priced H R q)
    (w : ∀ i, member H R d (u i)) {J : Type} [LinearOrder J] {F : Fibre H J S}
    (post : Posts R u F) (cmp : Comparison R D H d (pool R d H key q) F) :
    Nonempty (Children H (pool R d H key p) F u) := by
  obtain ⟨B,l,r,_⟩ := R5WBranches.children R names s a b₀ w post cmp
  refine ⟨⟨B.exit,B.flag,B.uses,B.body,?_,B.live,B.support,B.enroll⟩⟩
  intro i j h x e
  obtain ⟨mem,lt,_⟩ := B.closed i j h e
  refine ⟨mem,lt,?_⟩
  rw [l] at h
  have t := direct R (z := addr R H u i) (j := j)
    ((congrFun (congrFun R.less _) _).mp ((num_lt names _ _).mpr h))
  obtain ⟨ip,eq⟩ := R5WBranches.address R H w i
  have move := ((s.atRoot R ip).move _ t.2.1).2.1
  change p.size (B.body.kid i j) < p.size (u i)
  rw [r,← eq,comp_apply,R5WBranches.child,(b _).1,(b _).1]
  apply cast_order R names
  simp only [weight,R5WBranches.word,col,move,layer,site,R.left_pair,R.right_pair]
  exact strict R t.1 t.2.1

variable {ex : Bool} {M : Thin.Model ex n V}

omit [LinearOrder K] [LinearOrder L] in
theorem input (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (R5WFreeze.checks D Q))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (R5WFreeze.checks D Q) d t ∧ Source R D d ∧ R5WMixed.RowLaws R D d ∧
      (∀ i, (R5WChanges.extra D Q).check R (d i)) ∧
      ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (p : Ranking H),
        Compares H R D d key ∧ Priced R H p ∧ Nonempty (Input H D d (pool R d H key p) p) ∧
        ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), R5WFreeze.Front R H D d k ∧
          ∃ u, R5WFreeze.Seed R H D u ∧ Admissible H u ∧ (∀ i, member H R d (u i)) ∧
            Nonempty (R5WRead.Rule V (fun x y => Ticket R H u y ∧ k y < k x)) ∧
            (let C := pool R d H key p
             letI := numOrder H
             letI := numBot (H := H) h
             ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
               tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u) := by
  let H := M.toHeadData
  obtain ⟨t,b,L,o,key,q,a,b₀,I,_⟩ := verified_input R names c v old ok
  obtain ⟨p,price,_⟩ := reprice R names b₀
  obtain ⟨J⟩ := rerank R names price I
  obtain ⟨src,sound,more⟩ := R5WMixed.source R ok b
  have law := R5WMixedRows.laws R names src b old fall (fun i => (more i).1)
  have desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i) := by
    intro i j ij
    exact (c.edge R ((marked c R _).mpr (ok j)) ((marked c R _).mpr (ok i))).mpr
      (fall _ _ ((congrFun (congrFun R.less _ ) _).mp ((num_lt names _ _).mpr ij)))
  obtain ⟨F,u,adm,sh,best,bad⟩ := first_bad names h mix old desc J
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
  obtain ⟨B⟩ := children R names src a price b₀ mem (issue_posts R _ _ _) cmp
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
end
end R5WCrossSize
