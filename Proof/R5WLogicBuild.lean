import R5WLogicRow

/-! Low recursion on an entire actual row. The induction statement asks
for a witness in each later pool separately. Three Def steps suffice. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower HullTriangle
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {Z N : Num V} {d i j s t u g h : U}
  {φ : Rule V} {D : Data H k N} {B : Finset U}

def Clean (V : ℕ → U → U → Prop) (d g : U) :=
  ∀ z, Mem V z g → ∃ i, Mem V i d ∧ ∃ x : Old V, Graph.Pair V z i x.val

/-- Extract exactly the legal bits from a pool covering every prefix. -/
theorem finish (H : HeadData V) (o : Head.Ord V d) (p : Low V φ) (tr : Head.Trans V u)
    (allDone : ∀ i, Mem V i d → ∃ g, Mem V g u ∧ Valid V φ d i g) :
    ∃ g, Valid V φ d d g ∧ Clean V d g := by
  let Q := fun z => ∃ i, Mem V i d ∧ ∃ x : Old V, Graph.Pair V z i x.val ∧ scan V φ d u i x
  have small : Def V {id} Q := by
    refine exists_mem (Term.const d) (exOld H (P := fun w x => Graph.Pair V w.1 w.2 x.val ∧
      scan V φ d u w.2 x) ?_)
    intro Y Δ π m x b
    let l := m.term (Term.snd {id} (id : U → U))
    exact (PacketTower.pair (m.term (ident.fst id)) l b).and
      (known_scan H p d (Term.const u) _ (Map.refl _) _ x l b)
  let f := fun z : {x // Mem V x u} => z.val
  obtain ⟨g,sub,e⟩ := (small.comp (Δ := {f}) f (by rintro _ rfl; exact .inl rfl)).separate
    H u (fun z => z.property)
  have good (z : U) (m : Mem V z g) : Q z := (e ⟨z,sub _ m⟩).mp m
  have atBit (i : U) (mi : Mem V i d) (x : Old V) : view V g i x ↔ scan V φ d u i x := by
    constructor
    · rintro ⟨z,m,l⟩
      obtain ⟨j,_,y,q,a⟩ := good z m
      obtain ⟨rfl,r⟩ := q.injective l
      obtain rfl : y = x := Subtype.ext r
      exact a
    rintro ⟨h,m,v,z,n,q⟩
    exact ⟨z,(e ⟨z,tr _ m _ n⟩).mpr ⟨i,mi,x,q,h,m,v,z,n,q⟩,q⟩
  refine ⟨g,?_,fun z m => ?_⟩
  · intro i mi _ x
    obtain ⟨h,m,v⟩ := allDone i mi
    have same : prior V (view V g) i = prior V (scan V φ d u) i := by
      funext j y
      exact propext (and_congr_right fun l => atBit j (o.1 _ mi _ l) y)
    rw [atBit i mi,same,scan_eq H o mi m v,← v i mi (.inr rfl)]
    exact ⟨fun ⟨_,_,a,b⟩ => (coherent H o (.inl mi) (.inl mi) a v mi
      (.inr rfl) (.inr rfl) x).mp b,fun b => ⟨h,m,v,b⟩⟩
  obtain ⟨i,l,y,q,_⟩ := good z m
  exact ⟨i,l,y,q⟩

namespace Layout
variable (L : Layout D d B)

def Done (φ : Rule V) (s : U) :=
  ∃ i, Mem V i D.d ∧ L.pos s i ∧ ∀ j, Mem V j D.d → Mem V i j →
    ∃ g, Mem V g (D.L (D.start j)) ∧ Valid V φ d s g

theorem done_def (p : Low V φ) : Def V {id} (L.Done φ) := by
  let a := Term.snd {id} (id : U → U)
  let b := Term.snd (up {id} id) (id : U → U)
  let c := Term.snd (up (up {id} id) id) (id : U → U)
  let l := Term.snd (up (up (up {id} id) id) id) (id : U → U)
  let s := ((((ident.fst id).fst id).fst id).fst id).fst (id : U → U)
  have q := exists_mem (Term.const D.d) ((L.small (ident.fst id) a).and
    (forall_mem (Term.const D.d) ((Def.mem (a.fst id) b).imp
      (exists_mem (Term.const D.c) ((Def.entry (Term.const D.startGraph) (b.fst id) c).and
        (atLevel H D.g c (exists_mem l (valid_def H p d s (Term.snd _ _)))))))))
  let F : Family V D.c D.g D.last D.L := ⟨D.run,D.rows⟩
  apply q.congr
  intro x
  constructor
  · rintro ⟨i,m,e,r⟩
    refine ⟨i,m,e,fun j n h => ?_⟩
    obtain ⟨t,mt,f,w,a,g,mg,v⟩ := r j n h
    obtain rfl := (D.startEntry j n t).mp f
    obtain rfl := (F.iff (.inl mt)).mp a
    exact ⟨g,mg,v⟩
  rintro ⟨i,m,e,r⟩
  refine ⟨i,m,e,fun j n h => ?_⟩
  have c := (D.stage j n).2
  exact ⟨_,c,(D.startEntry j n _).mpr rfl,_,(F.iff (.inl c)).mpr rfl,r _ n h⟩
end Layout

/-- The support is chosen before the later packet. -/
def Ready (V : ℕ → U → U → Prop) (d : U) (φ : Rule V) (B : Finset U) :=
  ∀ u a b f t, Head.Trans V a → (∀ z ∈ B, Mem V z a) → Mem V u a →
    Truth.RowTest V a f t → Levels.Def V (Truth.tests V) b a f t →
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ write V φ d u z

theorem support (H : HeadData V) (p : Low V φ) (d : U) :
    ∃ B, d ∈ B ∧ Ready V d φ B := by
  classical
  obtain ⟨B,v⟩ := placement H (write_def H p d (ident.fst id) (Term.snd _ _))
  refine ⟨insert d B,Finset.mem_insert_self ..,?_⟩
  intro u a b f t tr par m
  refine v u a b f t tr (fun z h => par z (Finset.mem_insert_of_mem h)) ?_
  rintro _ (rfl|⟨⟨l,e⟩,rfl⟩)
  · exact .inl fun _ => rfl
  obtain rfl : l = id := e
  exact .inr ⟨_,m,fun _ => rfl⟩

namespace Layout
variable (L : Layout D d B)

theorem extend (o : Head.Ord V d) (md : d ∈ B) (r : Ready V d φ B) (ms : Mem V s d)
    (ih : ∀ t, Mem V t s → L.Done φ t) : L.Done φ s := by
  obtain ⟨i,mi,ps⟩ := L.total s ms
  let u := D.L (D.start i)
  have past (t : U) (m : Mem V t s) : ∃ g, Mem V g u ∧ Valid V φ d t g := by
    obtain ⟨l,_,a,f⟩ := ih t m
    exact f i mi (L.strict m a ps)
  refine ⟨i,mi,ps,fun j mj ij => ?_⟩
  have cj := (D.stage j mj).2
  have below (z : U) (m : Mem V z (D.start j)) := D.run.1.1 _ cj _ m
  obtain ⟨a,ma,sa⟩ := D.successor mj (D.inc _ _ ij mj)
  obtain ⟨b,mb,sb⟩ := D.successor mj ma
  obtain ⟨c,mc,sc⟩ := D.successor mj mb
  have stepA := D.step (.inl (below _ ma)) sa
  have stepB := D.step (.inl (below _ mb)) sb
  have inc (z : U) (m : Mem V z u) := stepB.sub H (stepA.sub H m)
  obtain ⟨f,t,_,test⟩ := D.truth (.inl (below _ mb))
  obtain ⟨g,m,e⟩ := r u _ _ _ _ (D.trans _ (.inl (below _ mb)))
    (fun z h => inc _ (L.params ps z h)) (stepB.sub H (stepA.level H (D.contains mi)))
    test (D.defn (.inl (below _ mc)) sc test)
  refine ⟨g,D.nested _ _ mc (.inl cj) _ m,validate H o ms past ?_⟩
  intro l ml x
  constructor
  · rintro ⟨z,h,q⟩
    obtain ⟨_,k,_,y,v,w⟩ := (e z).mp h
    obtain ⟨rfl,eq⟩ := v.injective q
    obtain rfl : y = x := Subtype.ext eq
    exact w
  intro w
  have tr := D.trans _ (.inl (D.stage _ mi).2)
  obtain ⟨z,mz,q⟩ := stepA.pair stepB (tr _ (L.params ps d md) _ ml)
    (tr _ (D.contains mi) _ ((H.old _).mp x.property))
  exact ⟨z,(e z).mpr ⟨mz,l,ml,x,q,w⟩,q⟩
end Layout

/-- An actual internal graph for every bounded rule, with no external
well-foundedness, choice scheme, or real-closure premise. -/
theorem build (M : Universe Truth.checks k true V) (D : Data M.toHeadData k Z)
    (zero : Index.Zero V Z.val) (φ : Rule V) (p : Low V φ) :
    ∃ g, Valid V φ D.d D.d g ∧ Clean V D.d g := by
  let H := M.toHeadData
  have o := D.grid.2.2.1
  obtain ⟨B,md,r⟩ := support H p D.d
  obtain ⟨N,E,⟨L⟩⟩ := place M D zero B
  refine finish H o p (E.trans _ (.inl (E.stage _ L.last).2)) ?_
  intro i mi
  have eq : L.Done φ i := by
    by_contra n
    obtain ⟨s,ms,b,j⟩ := minimal H o (L.done_def p).neg ⟨i,mi,n⟩
    exact b (L.extend o md r ms fun t l => not_not.mp (j t l))
  obtain ⟨j,_,q,v⟩ := eq
  exact v _ L.last (L.room q)

/-- No packet or arithmetic names need be supplied by the caller. -/
theorem whole_row (M : Universe Truth.checks k true V) :
    ∃ (Z : Num V) (D : Data M.toHeadData k Z), Index.Zero V Z.val ∧
      ∀ φ : Rule V, Low V φ → ∃ g, Valid V φ D.d D.d g ∧ Clean V D.d g := by
  obtain ⟨z,m,e⟩ := PacketTower.zero M.toHeadData
  let Z : Num V := ⟨z,(M.numbers _).mpr m⟩
  obtain ⟨D,_⟩ := PacketTower.all M Z
  exact ⟨Z,D,e,build M D e⟩

#print axioms finish
#print axioms Layout.done_def
#print axioms support
#print axioms Layout.extend
#print axioms build
#print axioms whole_row
end R5WLogic
