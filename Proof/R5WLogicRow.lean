import R5WLogicTable

/-! Translate a whole row, retaining a bounded formula for the matching
between the two ordinal coordinates. The new row follows every parameter. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {Z N : Num V} {d i j s t u g h : U}

theorem row_iff (g u w i : U) : Index.Row V g u w i ↔
    ∃ x, Graph.Pair V x u w ∧ Graph.Entry V g x i := by
  constructor
  · rintro ⟨p,m,x,a,b⟩
    exact ⟨x,a,p,m,b⟩
  rintro ⟨x,a,p,m,b⟩
  exact ⟨p,m,x,a,b⟩

theorem grid_word (D : Data H k Z) (zero : Index.Zero V Z.val) (m : Mem V i D.d) :
    ∃ w, GridFormula.Word V (List.replicate k H.height) w ∧ Index.Row V D.f Z.val w i := by
  obtain ⟨x,p,n,a⟩ := (D.grid.2.2.2.2.2.1 i).mp m
  obtain ⟨y,j,⟨l,w,b,c,v⟩,r⟩ := D.grid.2.2.2.1 _ n
  obtain ⟨rfl,rfl⟩ := a.injective r
  obtain rfl : l = Z.val := c.resolve_left (zero _)
  exact ⟨w,v,p,n,x,b,a⟩

theorem grid_valid (D : Data H k Z) (r : Index.Row V D.f Z.val u i) :
    GridFormula.Word V (List.replicate k H.height) u := by
  obtain ⟨p,n,x,b,a⟩ := r
  obtain ⟨y,j,⟨l,w,c,_,v⟩,r⟩ := D.grid.2.2.2.1 _ n
  obtain ⟨rfl,rfl⟩ := a.injective r
  obtain ⟨_,rfl⟩ := b.injective c
  exact v

theorem grid_lt (D : Data H k Z) (a : Index.Row V D.f s u i) (b : Index.Row V D.f s t j) :
    Mem V i j ↔ GridFormula.Earlier V k u t := by
  obtain ⟨x,p,q⟩ := (row_iff ..).mp a
  obtain ⟨y,r,l⟩ := (row_iff ..).mp b
  rw [← (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨q,l⟩).2]
  constructor
  · rintro ⟨_,_,_,_,f,g,e⟩
    obtain ⟨rfl,rfl⟩ := p.injective f
    obtain ⟨rfl,rfl⟩ := r.injective g
    exact (e.resolve_left (Canonical.irreflexive H _)).2
  exact fun e => ⟨_,_,_,_,p,r,.inr ⟨rfl,e⟩⟩

structure Layout (D : Data H k N) (d : U) (B : Finset U) where
  pos : U → U → Prop
  stop : U
  last : Mem V stop D.d
  total : ∀ s, Mem V s d → ∃ j, Mem V j D.d ∧ pos s j
  room : ∀ {s i}, pos s i → Mem V i stop
  params : ∀ {s i}, pos s i → ∀ x ∈ B, Mem V x (D.L (D.start i))
  strict : ∀ {s t i j}, Mem V s t → pos s i → pos t j → Mem V i j
  small : ∀ {X : Type} {Γ : Set (X → U)} {s i : X → U}, Term Γ s → Term Γ i →
    Def V Γ (fun z => pos (s z) (i z))

theorem place (M : Universe Truth.checks k true V) (D : Data M.toHeadData k Z)
    (zero : Index.Zero V Z.val) (B : Finset U) :
    ∃ (N : Num V) (E : Data M.toHeadData k N), Nonempty (Layout E D.d B) := by
  let H := M.toHeadData
  obtain ⟨N,E,o,l,v,_,hl,mv,par,space⟩ := R4ReverseRecursion.fresh_row M B
  let pos := fun s i => ∃ w, Index.Row V D.f Z.val w s ∧ Index.Row V E.f l w i
  have bounds {s i} (a : pos s i) : Mem V o i ∧ Mem V i v := by
    obtain ⟨w,b,c⟩ := a
    obtain ⟨_,p,q⟩ := (row_iff ..).mp c
    exact space _ _ _ (grid_valid D b) p q
  refine ⟨N,E,⟨pos,v,mv,?_,fun a => (bounds a).2,?_,?_,?_⟩⟩
  · intro s ms
    obtain ⟨w,p,a⟩ := grid_word D zero ms
    obtain ⟨x,j,m,b,c⟩ := E.rank l (.inl hl) p
    exact ⟨j,m,w,a,(row_iff ..).mpr ⟨x,b,c⟩⟩
  · intro s i a x mx
    have mi := E.grid.2.2.1.1 _ mv _ (bounds a).2
    exact E.nested _ _ (E.inc _ _ (bounds a).1 mi) (.inl (E.stage _ mi).2) x (par x mx)
  · rintro s t i j a ⟨w,b,c⟩ ⟨y,f,g⟩
    exact (grid_lt E c g).mpr ((grid_lt D b f).mp a)
  · intro X Γ s i a b
    obtain ⟨u,hu⟩ := parts H D.f
    obtain ⟨w,hw⟩ := parts H u
    have p := exists_mem (Term.const w) ((row H D.f (Term.const Z.val)
      (Term.snd Γ id) (a.fst id)).and (row H E.f (Term.const l) (Term.snd Γ id) (b.fst id)))
    apply p.congr
    intro z
    constructor
    · exact fun ⟨y,_,m,n⟩ => ⟨y,m,n⟩
    rintro ⟨y,⟨g,n,x,m,h⟩,f⟩
    exact ⟨y,(hw _ (hu _ n _ _ h).1 _ _ m).2,⟨g,n,x,m,h⟩,f⟩

#print axioms grid_word
#print axioms grid_lt
#print axioms place
end R5WLogic
