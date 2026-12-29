import R5HighRootPool
import R5HighBackSearch

/-! 同一旧图上构造最小闭母列与一空请求的最小坏列。两列均按真实跨层权重选取。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
namespace R5HighRoot
open R5WInternal R5WCode R5WBlocks R5WPool R5WBranches OneY.PairPTO.ACA Second R5WDescent R5WSeed Function
open OmegaY.PTO.Gap Thin Reduct R5KProgram R4Forest HeadClock R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {d t : Num V → Num V} {A : Raw (Tests V)}

structure Request (H : HeadData V) (D : Decoder m) (d : Num V → Num V) (A : Raw (Tests V)) where
  names : BareRun.Named H
  h : letI := numOrder H; KeyDecode.Numbers A
  mix : NatPlus.Mixed H A
  old : Admissible H (OldInduction.old H ∘ d)
  fall : ∀ i j, i < j → Earlier R (d j) (d i)
  src : Source R D d
  law : R5WMixed.RowLaws R D d
  I : Type
  [oI : LinearOrder I]
  key : Old V → I
  r : Ranking H
  cmp : Compares H R D d key
  cost : R5WCrossSize.Priced R H r
  input : Input H D d (pool R d H key r) r
  u : Num V → Old V
  ad : Admissible H u
  mem : ∀ i, member H R d (u i)
  K : Type
  [oK : LinearOrder K]
  front : Old V → K
  order : R5WMixed.Orders R H D d front
  seed : R5WFreeze.Seed R H D u
  graph : ClosedGraph V (R5WMixed.table R H u front r)
  v : Num V → Old V
  F : letI := numOrder H; letI := numBot (H := H) h; Tails (Num V) (Old V)
  adm : letI := numOrder H; letI := numBot (H := H) h; F.admissible = Admissible H
  shift : letI := numOrder H; letI := numBot (H := H) h; F.shift = (PA.numbers A).plus
  closed : let C := pool R d H key r; letI := numOrder H; letI := numBot (H := H) h
           Best C F r.rank () u
  first : let Z := R5WMixed.fibre R H u front r; letI := numOrder H; letI := numBot (H := H) h
          Best Z F r.rank ↑(zero H) v

attribute [instance] Request.oI Request.oK

theorem request (names : BareRun.Named H) (vl : Constructible Truth.checks (part V))
    (c : Certified D T) (b : Book R H D (R5WFreeze.checks D Q) d t)
    (old : Admissible H (OldInduction.old H ∘ d)) (ok : ∀ i, Marked R D (d i))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder H; KeyDecode.Numbers A) (mix : NatPlus.Mixed H A) :
    Nonempty (Request R H D d A) := by
  obtain ⟨L,o,key,q,a,b₀,I,_⟩ := build R vl names c ok
    (fun i => (b.finalCheck i).1.1.2) (fun i => (b.finalCheck i).2.2.1)
  obtain ⟨p,price,_⟩ := R5WCrossSize.reprice R names b₀
  obtain ⟨J⟩ := R5WCrossSize.rerank R names price I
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
  have cmp := R5WMixed.comparison R src a ord u q law
  obtain ⟨B⟩ := R5WCrossSize.children R names src a price b₀ mem (issue_posts R _ _ _) cmp
  obtain ⟨y,read,ticket,lt⟩ := bad _ B
  obtain ⟨dom,hit⟩ := R5WMixed.domain R names ad
  obtain ⟨less⟩ := R5WMixed.less R names src mem ord
  obtain ⟨prio⟩ := R5WCrossSize.on_numbers R names price (P := Ticket R H u) (by
    rintro _ ⟨_,_,_,_,_,_,_,rfl⟩; exact ⟨_,rfl⟩)
  obtain ⟨rel,edge⟩ := less.square H hit
  obtain ⟨rank,priority⟩ := prio.square H hit
  let Z := R5WMixed.table R H u k p
  have graph : ClosedGraph V Z := by
    refine ⟨dom,rel,fun x => (hit x).trans (R5WMixed.member_iff R (k := k) p x).symm,fun x y => ?_⟩
    simp only [Z,R5WMixed.table,R5WMixed.member_iff,edge]
  have pr (x y) (l : Z.member x) (z : Z.member y) :
      Graph.Entry (part V) rank x y ↔ p.rank x ≤ p.rank y :=
    (priority x y).trans ((and_iff_right ((R5WMixed.member_iff R (k := k) p x).mp l)).trans
      (and_iff_right ((R5WMixed.member_iff R (k := k) p y).mp z)))
  have cand : letI := numOrder H; letI := numBot (H := H) h; Z.candidate F () y := by
    letI := numOrder H
    letI := numBot (H := H) h
    exact ⟨by rw [adm]; exact read,fun i => ⟨(ticket i).1,rfl⟩,lt⟩
  obtain ⟨v,bv⟩ := pick graph names h p rank pr F adm ⟨y,cand⟩
  refine ⟨⟨names,h,mix,old,fall,src,law,L,key,p,a,price,J,u,ad,mem,K,k,ord,?_,graph,v,F,adm,sh,best,?_⟩⟩
  · have tickets (i) : Ticket R H u (v i) := by
      letI := numOrder H
      letI := numBot (H := H) h
      exact ((bv.valid.2.1 i).1).resolve_right id
    have av : Admissible H v := by
      letI := numOrder H
      letI := numBot (H := H) h
      rw [← adm]; exact bv.valid.1
    refine ⟨v,av,tickets,?_⟩
    intro i j l
    obtain ⟨x,ex,hx⟩ := R5WMixed.ticket R src mem (tickets j)
    obtain ⟨z,ez,hz⟩ := R5WMixed.ticket R src mem (tickets i)
    refine ⟨x,z,ex,ez,(ord _ _ hx hz).mp ?_⟩
    rw [← ex,← ez]
    letI := numOrder H
    letI := numBot (H := H) h
    exact bv.valid.2.2 l
  · letI := numOrder H
    letI := numBot (H := H) h
    refine ⟨⟨bv.valid.1,fun i => ⟨(bv.valid.2.1 i).1,rfl⟩,bv.valid.2.2⟩,?_⟩
    rintro i x ⟨z,w,rfl⟩ l
    exact bv.min i _ ⟨z,⟨w.1,fun j => ⟨(w.2.1 j).1,rfl⟩,w.2.2⟩,rfl⟩ l

end
end R5HighRoot
