import OneYTruth.Gap.HullListings
import OneYTruth.Gap.GOneGridTail
import OneYTruth.Gap.Original

/-!
Collection into one old set in the unmodified thin Gap model.
Bounded definitions may use arbitrary ambient parameters. The result
`collect` needs no real closure. `subsets_iff` and `sequence` isolate
exactly where the paper condensation argument is needed.
-/
set_option autoImplicit false
namespace R4ReverseRecursion
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HullClosure
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {i : ℕ} {ex : Bool}

/-- Reserve an entire k-dimensional row beyond all given parameters.
The index `v` is later even than the last point of that row. -/
theorem fresh_row {k : ℕ} (M : Universe Truth.checks k true V) (P : Finset U) :
    ∃ (N : Num V) (D : PacketTower.Data M.toHeadData k N) (o u v : U),
      Mem V o D.d ∧ Mem V u N.val ∧ Mem V v D.d ∧
      (∀ x ∈ P, Mem V x (D.L (D.start o))) ∧
      ∀ x y w, GridFormula.Word V (List.replicate k M.height) w →
        Graph.Pair V x u w → Graph.Entry V D.f x y → Mem V o y ∧ Mem V y v := by
  let H := M.toHeadData
  obtain ⟨s,r⟩ := PacketTower.packet_set H P
  obtain ⟨J,E,b,⟨pw,x,y,m,l,hx,hy,p,q,t⟩,h⟩ := PacketTower.covered M s
  have hm := PacketTower.finite_op H p (PacketTower.numeral H hx) ((H.numbers _).mp J.property)
  have hl := PacketTower.finite_op H q hm (PacketTower.numeral H hy)
  obtain ⟨u,mu,step⟩ := H.least.1.2 _ hl
  obtain ⟨n,mn,last⟩ := H.least.1.2 _ mu
  let N : Num V := ⟨n,(H.numbers _).mpr mn⟩
  have lu := (step _).mpr (.inr rfl)
  have un := (last _).mpr (.inr rfl)
  obtain ⟨D,d⟩ := PacketTower.all M N
  obtain ⟨i,mi,c,after⟩ := PacketTower.before_tail D pw t ((last _).mpr (.inl lu))
  have inc := D.include_last E mi (fun z mz => d i mi _ (c z mz))
  obtain ⟨w,hw⟩ := PacketTower.word_exists H k
  obtain ⟨e,v,mv,pe,entry⟩ := D.rank N.val (.inr rfl) hw
  refine ⟨N,D,i,u,v,mi,un,mv,r _ (D.trans _ (.inl (D.stage _ mi).2)) (inc _ h),?_⟩
  intro a j f wf pa aj
  exact ⟨after u lu _ _ _ wf pa aj,
    (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨aj,entry⟩).2.mp ⟨u,f,n,w,pa,pe,.inl un⟩⟩

/-- A numerical family of inhabited, boundedly definable subclasses
of the head has witnesses in one old set. -/
theorem collect (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (P : Num V → Old V → Prop)
    (p : Def V (up {nat} old) (fun z => P z.1 z.2))
    (ok : ∀ n, ∃ y, P n y) :
    ∃ B : Old V, ∀ n, ∃ y, Mem (part V) y B ∧ P n y := by
  let H := M.toHeadData
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  let C : Resources H A := ⟨ls,proj,M.no⟩
  obtain ⟨d,f,b,c,s,u,t,g,z,l,r,v,w,m⟩ := M.read A.zero
  rw [Truth.local_exact] at r
  have top : Levels.Through V c H.height := (r.2.2.2.1 _ _ _ _ m).1
  obtain ⟨G,eq,_,_,_,_⟩ := PacketTower.extract H (N := A.zero) l r m
  rw [← eq] at top
  have low (q : Cut H) : Levels.Through V G.c (label q) :=
    .inl (top.down G.run.1 q.property.2)
  let F : PacketTower.Family V G.c G.g G.last G.L := ⟨G.run,G.rows⟩
  let Q := fun (n : Num V) (q : Cut H) => ∃ y : Old V, Mem V y.val (G.L (label q)) ∧ P n y
  have small : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
    let Γ := up {nat (V := V)} (label (H := H))
    have test : Def V (up (up Γ id) old) (fun z => P z.1.1.1 z.2) := by
      apply p.comp (fun z : ((Num V × Cut H) × U) × Old V => (z.1.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact (((show Term {nat} (nat (V:=V)) from .inl rfl).fst label).fst id).fst old
    have q := PacketTower.atLevel H G.g (Term.snd {nat} label)
      (((Def.mem (Term.snd (up Γ id) old) ((Term.snd Γ id).fst old)).and test).ex (olds H))
    apply q.congr
    intro z
    constructor
    · rintro ⟨a,ha,y,hy,py⟩
      exact ⟨y,(F.iff (low z.2)).mp ha ▸ hy,py⟩
    exact fun t => ⟨_,(F.iff (low z.2)).mpr rfl,t⟩
  have total (n : Num V) : ∃ q, Q n q := by
    obtain ⟨y,py⟩ := ok n
    have lim : ¬ ∃ t, Levels.Before V t H.height := by
      rintro ⟨t,ht,hb⟩
      obtain ⟨j,mj,tj⟩ := limit H t ht
      rcases hb _ mj with e|rfl
      · exact irreflexive H _ (H.height_ord.2 _ ht _ e _ tj)
      exact irreflexive H _ tj
    have my : Mem V y.val (G.L H.height) := G.head.symm ▸ (H.old _).mp y.property
    obtain ⟨_,_,row⟩ := G.rows _ top
    obtain ⟨u,mu,a,v,t,row',mem⟩ :=
      ((G.run.2.2.2.1 _ _ _ _ row).2.2.2.2.1 ⟨fun e => e _ (omega_below H),lim⟩ _).mp my
    obtain rfl := G.unique row'
    obtain ⟨x,lx,hx⟩ := (chart H).lim _ (max_lt (gamma_lt H) (old_iff H ⟨u,.inl mu⟩ |>.mpr mu))
    obtain ⟨lo,lt⟩ := max_lt_iff.mp hx
    let cut : Cut H := ⟨x,lo,lx⟩
    exact ⟨cut,y,G.nested u _ lt (low cut) _ mem,py⟩
  have mono (n : Num V) : Monotone (Q n) := by
    rintro x y le ⟨z,mz,pz⟩
    rcases le.lt_or_eq with lt|rfl
    · exact ⟨z,G.nested _ _ lt (low y) _ mz,pz⟩
    exact ⟨z,mz,pz⟩
  obtain ⟨q,qall⟩ := C.bound Q small total mono
  obtain ⟨y,my,_⟩ := qall A.zero
  obtain ⟨j,lj,hj⟩ := PacketTower.succ H H.height_ord (i := label q) q.property.2
  have step := G.step (top.trans G.run.1 lj) hj
  have oldB : Mem V (G.L (label q)) H.carrier := by
    rw [← G.head]
    rcases lj with l|rfl
    · exact G.nested j _ l top _ (step.level H my)
    exact step.level H my
  exact ⟨⟨_,(H.old _).mpr oldB⟩,qall⟩

/-- Close a strictly larger cut above any given start under a bounded
family of extension demands. The output cut is approached from below.
No old set of all iterates or external well-foundedness is required. -/
theorem close_cut (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (s : Cut M.toHeadData) (P : Cut M.toHeadData → Cut M.toHeadData → Prop)
    (p : Def V (up {label} label) (fun z => P z.1 z.2))
    (ok : ∀ x, ∃ y, P x y) (inc : ∀ x y, P x y → x < y) :
    ∃ δ, s < δ ∧ ∀ x, x < δ → ∃ u v, x < u ∧ u < v ∧ v < δ ∧ P u v := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  obtain ⟨f,d,good⟩ := select_cut P p ok
  obtain ⟨b,w,z,step⟩ := iterate names.frame h s f d
  obtain ⟨a,bd⟩ := boundOfListed ls proj A M.no w
  have bound : Def V {label} (fun y : Cut H => ∀ n, b n ≤ y) := by
    let E := label (H := H)
    let L : Term {E} E := .inl rfl
    let N := nat (V := V)
    let B := up {E} N
    have l : Def V (up B E) (fun x => b x.1.2 = x.2) := by
      apply Def.comp w (fun x : (Cut H × Num V) × Cut H => (x.1.2,x.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact (Term.snd _ _).fst E
    obtain ⟨_,c⟩ := cuts H
    have q := ((l.and (cut_le (f := Prod.snd) (g := fun z => z.1.1)
      (Term.snd _ _) ((L.fst N).fst E))).ex c).all (BoundedDef.numbers H)
    exact q.congr fun _ => by simp
  obtain ⟨δ,upper,mn⟩ := least_cut bound ⟨a,bd⟩
  have edge (n) : P (b n) (b (A.S n)) := by rw [step]; exact good _
  have strict (n) : b n < δ := (inc _ _ (edge n)).trans_le (upper _)
  refine ⟨δ,z ▸ strict A.zero,fun x lt => ?_⟩
  obtain ⟨n,l⟩ : ∃ n, x < b n := by
    by_contra none
    exact lt.not_ge (mn x fun n => le_of_not_gt fun t => none ⟨n,t⟩)
  exact ⟨_,_,l,inc _ _ (edge n),strict _,edge n⟩

/-- `RealObj` uses the outer numerical domain, exactly as in `Reduct`. -/
def NoNewReals (V : ℕ → U → U → Prop) : Prop :=
  ∀ x, RealObj V x → V 9 x x

def NoNewSubsets (V : ℕ → U → U → Prop) : Prop :=
  ∀ (a : Old V) (x : U), (∀ z, Mem V z x → Mem V z a.val) → V 9 x x

private theorem image (H : HeadData V) (a g r : Old V) :
    ∃ t : Old V, ∀ y : Old V, Mem (part V) y t ↔ Mem (part V) y a ∧
      ∃ n : Old V, Mem (part V) n r ∧ Graph.Entry (part V) g n y := by
  let f := Formula.ex 5 (.and (bel 5 6) (Graph.entry 7 5 0))
  have m : Matrix false f := .exists' 5 rfl (.both (.mem _ _) (Pure.entry_matrix _ _ _))
  have fr : ¬f.free false 2 := by
    intro h
    simp only [f,bel,free,forall_const] at h
    have := Pure.entry_slots 7 5 0 2
    grind
  let σ := update (update (fun _ : ℕ => a) 6 r) 7 g
  obtain ⟨t,h⟩ := H.model.separate f m fr σ (fun _ _ => False)
  refine ⟨t,fun y => (h y).trans ?_⟩
  simp (disch := decide) only [f,σ,Real,bel,Graph.entry_real,Mem,update_self,update_of_ne]

theorem subsets_iff (H : HeadData V) (hc : Graph.HC (part V)) :
    NoNewReals V ↔ NoNewSubsets V := by
  constructor
  · intro closed a x sub
    by_cases non : ∃ t, Mem (part V) t a
    · obtain ⟨g,s⟩ := hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) a non
      let P := fun n : Num V => ∃ y : Old V,
        Graph.Entry V g.val n.val y.val ∧ Mem V y.val x
      have d : Def V {nat} P := by
        let u : Term {nat} (nat (V:=V)) := .inl rfl
        exact ((Def.entry (Term.const g.val) (u.fst old) (Term.snd _ _)).and
          (Def.mem (Term.snd _ _) (Term.const x))).ex (olds H)
      obtain ⟨r,real,eq⟩ := d.reals H
      let b : Old V := ⟨r,closed _ real⟩
      have bits (n : Num V) : Mem V n.val r ↔ P n := Iff.of_eq (congrFun eq n)
      obtain ⟨t,ht⟩ := image H a g b
      suffices e : x = t.val by rw [e]; exact t.property
      apply Canonical.ext H
      intro z
      constructor
      · intro m
        let y : Old V := ⟨z,H.closed a.property (sub _ m)⟩
        obtain ⟨j,hj⟩ := (s.2 y).mp (sub _ m)
        let n : Num V := ⟨j.val,(H.numbers _).mpr (s.1.domain hj)⟩
        exact (ht y).mpr ⟨sub _ m,j,(bits n).mpr ⟨y,(Image.entry_part H _ _ _).mp hj,m⟩,hj⟩
      intro m
      let y : Old V := ⟨z,H.closed t.property m⟩
      obtain ⟨_,j,bj,hj⟩ := (ht y).mp m
      let n : Num V := ⟨j.val,real j.val bj⟩
      obtain ⟨w,k,l⟩ := (bits n).mp bj
      have e := s.1.single hj ((Image.entry_part H g j w).mpr k)
      exact show Mem V y.val x from e.symm ▸ l
    · have eq : x = a.val := Canonical.ext H _ _ fun z =>
        ⟨sub z,fun mz => (non ⟨⟨z,H.closed a.property mz⟩,mz⟩).elim⟩
      rw [eq]; exact a.property
  exact fun sub x r => sub (NatPlus.wObj H) x fun z m => (H.numbers _).mp (r z m)

/-- An actual old graph, with no junk, for a boundedly definable
single-valued sequence of old objects. No codomain bound is assumed. -/
theorem sequence (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (closed : NoNewReals V) (P : Num V → Old V → Prop)
    (p : Def V (up {nat} old) (fun z => P z.1 z.2))
    (ok : ∀ n, ∃! y, P n y) :
    ∃ g : Old V, Graph.OnDomain (part V) g (NatPlus.wObj M.toHeadData) ∧
      ∀ n y, Graph.Entry (part V) g (OldInduction.old M.toHeadData n) y ↔ P n y := by
  let H := M.toHeadData
  obtain ⟨B,hB⟩ := collect M names P p (fun n => (ok n).exists)
  obtain ⟨a,ha⟩ := TestGraphs.product H.model (NatPlus.wObj H) B
  let X := {x : Old V // Mem (part V) x a}
  let code := fun z : X => z.val.val
  let Γ := up {code} (nat (V:=V))
  have pred : Def V (up Γ old) (fun z => P z.1.2 z.2) := by
    apply p.comp (fun z : (X × Num V) × Old V => (z.1.2,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = nat := hj
    exact (Term.snd _ _).fst old
  let var : Term {code} code := .inl rfl
  have d : Def V {code} (fun x => ∃ n : Num V, ∃ y : Old V,
      Graph.Pair V (code x) n.val y.val ∧ P n y) :=
    (((PacketTower.pair ((var.fst nat).fst old) ((Term.snd _ _).fst old)
      (Term.snd _ _)).and pred).ex (olds H)).ex (numbers H)
  obtain ⟨G,sub,spec⟩ := d.separate H a.val (fun x => x.property)
  let g : Old V := ⟨G,(subsets_iff H M.hc).mp closed a G sub⟩
  have entries (n : Num V) (y : Old V) :
      Graph.Entry (part V) g (OldInduction.old H n) y ↔ P n y := by
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨j,w,r,t⟩ := (spec ⟨z,sub _ m⟩).mp m
      obtain ⟨l,k⟩ := r.injective ((Image.pair_part H _ _ _).mp h)
      obtain rfl : j = n := Subtype.ext l
      obtain rfl : w = y := Subtype.ext k
      exact t
    intro py
    obtain ⟨x,m,px⟩ := hB n
    obtain rfl : x = y := (ok n).unique px py
    obtain ⟨z,q⟩ := Image.pair H.model (OldInduction.old H n) x
    have e := (ha z).mpr ⟨_,(H.numbers _).mp n.property,x,m,q⟩
    exact ⟨z,(spec ⟨z,e⟩).mpr ⟨n,x,(Image.pair_part H _ _ _).mp q,px⟩,q⟩
  refine ⟨g,⟨?_,?_⟩,entries⟩
  · intro z m
    obtain ⟨x,hx,y,_,q⟩ := (ha z).mp (sub _ m)
    exact ⟨x,y,hx,q⟩
  intro z mz
  let n : Num V := ⟨z.val,(H.numbers _).mpr mz⟩
  have e : z = OldInduction.old H n := Subtype.ext rfl
  rw [e]
  obtain ⟨y,py,u⟩ := ok n
  exact ⟨y,(entries n y).mpr py,fun w l => u w ((entries n w).mp l)⟩

/-- A declared order must be proved in every named expansion of a
model. No arithmetical frame hypothesis needs to be added to G. -/
theorem readback (i : ℕ) (T : Declared.Order) :
    Original.proves i T ↔
      ∀ {X : Type} [Nonempty X] (R : ℕ → X → X → Prop) (M : Model true i R),
        BareRun.Named M.toHeadData →
          IsStrictTotalOrder {x // Descent.inside (Tests R) T.dom x}
            (fun x y => Tests R T.rel x.val y.val) ∧
          Descent.OnDomain (Tests R) (Reals R) T.dom T.rel := by
  rw [Original.proves_iff,Declared.proves,← Defined.remove_core,Defined.proof_iff]
  constructor
  · intro proof X _ R M g
    letI := g.frame.sorts.num
    obtain ⟨x⟩ := g.frame.sorts.num
    obtain ⟨a,ha⟩ := g.frame.aca.existsSet
    exact (Descent.declared_real g.frame.aca _ _).mp
      (proof R M g (fun _ => x) (fun _ => a) (fun _ => ha))
  intro good X _ R M g _ _ _
  letI := g.frame.sorts.num
  exact (Descent.declared_real g.frame.aca _ _).mpr (good R M g)

/-- The path graph is a *single* real and every edge is domain-restricted.
This is the exact negative assertion needed for the forest proof. -/
theorem no_path (i : ℕ) (T : Declared.Order) :
    Original.proves i T ↔
      ∀ {X : Type} [Nonempty X] (R : ℕ → X → X → Prop) (M : Model true i R),
        BareRun.Named M.toHeadData →
          IsStrictTotalOrder {x // Descent.inside (Tests R) T.dom x}
            (fun x y => Tests R T.rel x.val y.val) ∧
          ¬ ∃ A, Reals R A ∧ Descent.Path (Tests R)
            (Descent.restrict (Tests R) T.dom T.rel) A := by
  rw [readback]
  have key {X : Type} [Nonempty X] (R : ℕ → X → X → Prop) (M : Model true i R)
      (g : BareRun.Named M.toHeadData) :
      Descent.OnDomain (Tests R) (Reals R) T.dom T.rel ↔
      ¬ ∃ A, Reals R A ∧ Descent.Path (Tests R)
        (Descent.restrict (Tests R) T.dom T.rel) A := by
    letI := g.frame.sorts.num
    obtain ⟨x⟩ := g.frame.sorts.num
    rw [← Descent.domain_iff (ρ := fun _ => x) (η := fun _ _ => False) g.frame.aca]
    exact not_congr (Descent.descending_real _ _)
  constructor
  · intro h X _ R M g
    exact (and_congr_right fun _ => key R M g).mp (h R M g)
  intro h X _ R M g
  exact (and_congr_right fun _ => key R M g).mpr (h R M g)

#print axioms no_path
#print axioms fresh_row
#print axioms collect
#print axioms close_cut
#print axioms subsets_iff
#print axioms sequence
#print axioms readback
end R4ReverseRecursion
