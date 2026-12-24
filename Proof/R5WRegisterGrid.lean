import R5WClockRead

/-! Transport every position of the five-row packet into the same late packet. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock BoundedDef PacketTower
open R5WClock R5WLogic
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k n : ℕ}
  {N : Num V} {Γ : Set (X → U)}

def num (H : HeadData V) : ℕ → Num V := Nat.rec
  ⟨_,(H.numbers _).mpr (PacketTower.zero H).choose_spec.1⟩ (fun _ => bump H)

theorem inc (H : HeadData V) : StrictMono (fun j => HeadClock.cast H (num H j)) :=
  strictMono_nat_of_lt_succ (fun j => bump_gt H (num H j))

theorem rows {u : U} (h : Levels.Through V (num H k).val u) :
    ∃ j : Fin (k+1), (num H j.val).val = u := by
  induction k with
  | zero => exact ⟨0,(h.resolve_left ((PacketTower.zero H).choose_spec.2 u)).symm⟩
  | succ k ih =>
    rcases h with h|rfl
    · obtain ⟨i,rfl⟩ := ih (((bump_exists H (num H k)).choose_spec u).mp h)
      exact ⟨i.castSucc,rfl⟩
    exact ⟨Fin.last _,rfl⟩

theorem unpack {u : U} (h : GridFormula.Word V (List.replicate k H.height) u) :
    ∃ f, RowRec.pack H k f = u := by
  induction k generalizing u with
  | zero => exact ⟨Fin.elim0,PacketTower.zero_eq H (PacketTower.zero H).choose_spec.2 h⟩
  | succ k ih =>
    rw [List.replicate_succ] at h
    obtain ⟨x,t,q,a,b⟩ := h
    obtain ⟨f,rfl⟩ := ih b
    refine ⟨Fin.cons (α := fun _ => Axis H) ⟨x,a⟩ f,?_⟩
    exact ((HeadBackground.base H).pair_eq q).symm

abbrev Five (H : HeadData V) (k : ℕ) := Data H k (num H 4)

variable (D : Five H k)

theorem row_unique (E : Data H k N) {s w i j : U} (a : Index.Row V E.f s w i)
    (b : Index.Row V E.f s w j) : i = j := by
  obtain ⟨x,p,q⟩ := (row_iff ..).mp a
  obtain ⟨y,r,l⟩ := (row_iff ..).mp b
  obtain rfl := Val.Bounded.pair_unique H p r
  obtain ⟨g,m,v⟩ := q
  obtain ⟨_,_,ok,e⟩ := E.grid.2.2.2.1 g m
  obtain ⟨rfl,rfl⟩ := v.injective e
  obtain ⟨_,_,u⟩ := E.grid.2.2.2.2.1 _ ok
  exact (u _ ⟨g,m,v⟩).trans (u _ l).symm

def rowNum (H : HeadData V) (j : Fin 5) := (num H j.val).val

theorem locate (p : Pos H k 5) :
    ∃ i, Mem V i D.d ∧ Index.Row V D.f (rowNum H (ofLex p).1) (word p) i := by
  have l : Levels.Through V (num H 4).val (rowNum H (ofLex p).1) := by
    have h := (ofLex p).1.isLt
    rcases (show (ofLex p).1.val ≤ 4 by omega).lt_or_eq with lt|e
    · exact .inl (inc H lt)
    exact .inr (congrArg (fun i => (num H i).val) e)
  obtain ⟨x,i,m,a,b⟩ := D.rank _ l (show GridFormula.Word V (List.replicate k H.height)
    (word p) from RowRec.pack_word _)
  exact ⟨i,m,(row_iff ..).mpr ⟨x,a,b⟩⟩

def time (p : Pos H k 5) := (locate D p).choose

theorem inside (p : Pos H k 5) : Mem V (time D p) D.d := (locate D p).choose_spec.1

theorem entry (p : Pos H k 5) : Index.Row V D.f (rowNum H (ofLex p).1) (word p) (time D p) :=
  (locate D p).choose_spec.2

theorem earlier {p q : Pos H k 5} (l : p < q) : Mem V (time D p) (time D q) := by
  obtain ⟨x,a,b⟩ := (row_iff ..).mp (entry D p)
  obtain ⟨y,c,d⟩ := (row_iff ..).mp (entry D q)
  refine (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨b,d⟩).2.mp ⟨_,_,_,_,a,c,?_⟩
  rcases Prod.Lex.lt_iff.mp l with l|⟨e,l⟩
  · exact .inl (inc H l)
  exact .inr ⟨congrArg (rowNum H) e,packed_lt l⟩

theorem time_iff {p q : Pos H k 5} : Mem V (time D p) (time D q) ↔ p < q := by
  refine ⟨fun l => ?_,earlier D⟩
  rcases lt_trichotomy p q with a|rfl|a
  · exact a
  · exact (irreflexive H _ l).elim
  exact (irreflexive H _ (D.grid.2.2.1.2 _ (inside D p) _ (earlier D a) _ l)).elim

variable {B : Finset U} {F : Data H k N} (S : Schedule F B 5)

def matchRow (s i : U) := ∃ j : Fin 5, ∃ w, Index.Row V D.f (rowNum H j) w s ∧
  Index.Row V F.f (S.row j).val w i

theorem matched {s i : U} (a : matchRow D S s i) : ∃ p, time D p = s ∧ S.index p = i := by
  obtain ⟨j,w,b,c⟩ := a
  obtain ⟨g,m,x,l,y⟩ := b
  obtain ⟨_,_,⟨_,_,q,_,v⟩,r⟩ := D.grid.2.2.2.1 g m
  obtain ⟨rfl,rfl⟩ := y.injective r
  obtain ⟨rfl,rfl⟩ := l.injective q
  obtain ⟨f,e⟩ := unpack (H := H) v
  let p : Pos H k 5 := toLex (j,toLex f)
  have hw : word p = w := e
  rw [← hw] at c l
  exact ⟨p,row_unique D (entry D p) ⟨g,m,x,l,y⟩,
    row_unique F ((row_iff ..).mpr (S.entry p)) c⟩

def layout : Layout F D.d B where
  pos := matchRow D S
  stop := S.stop
  last := S.last
  total := by
    intro s m
    obtain ⟨x,g,y,a⟩ := (D.grid.2.2.2.2.2.1 s).mp m
    obtain ⟨_,_,⟨_,w,q,r,v⟩,b⟩ := D.grid.2.2.2.1 g y
    obtain ⟨rfl,rfl⟩ := a.injective b
    obtain ⟨j,rfl⟩ := rows (H := H) (k := 4) r
    obtain ⟨f,rfl⟩ := unpack (H := H) v
    let p : Pos H k 5 := toLex (j,toLex f)
    exact ⟨_,S.inside p,j,_,⟨g,y,x,q,a⟩,(row_iff ..).mpr (S.entry p)⟩
  room := by
    intro s i a
    obtain ⟨p,_,rfl⟩ := matched D S a
    exact S.within p
  params := by
    intro s i a
    obtain ⟨p,_,rfl⟩ := matched D S a
    exact S.params p
  strict := by
    intro s t i j l a b
    obtain ⟨p,rfl,rfl⟩ := matched D S a
    obtain ⟨q,rfl,rfl⟩ := matched D S b
    exact S.strict ((time_iff D).mp l)
  small := by
    intro X Γ s i a b
    refine Def.any (p := fun j z => ∃ w, Index.Row V D.f (rowNum H j) w (s z) ∧
      Index.Row V F.f (S.row j).val w (i z)) H.height ?_
    intro j
    obtain ⟨u,hu⟩ := parts H D.f
    obtain ⟨w,hw⟩ := parts H u
    apply (exists_mem (Term.const w) ((row H D.f (Term.const (rowNum H j))
      (Term.snd Γ id) (a.fst id)).and (row H F.f (Term.const (S.row j).val)
      (Term.snd Γ id) (b.fst id)))).congr
    intro z
    constructor
    · exact fun ⟨y,_,m,n⟩ => ⟨y,m,n⟩
    rintro ⟨y,⟨g,n,x,m,h⟩,f⟩
    exact ⟨y,(hw _ (hu _ n _ _ h).1 _ _ m).2,⟨g,n,x,m,h⟩,f⟩

/-- A single graph on all five rows. Each prefix is available in the start
layer of every later scheduled position of the same witness packet. -/
theorem five (M : Model true (n+1) V) (D : Five M.toHeadData (n+2))
    {φ : R5WLogic.Rule V} (low : Low V φ) :
    ∃ g, Valid V φ D.d D.d g ∧ Clean V D.d g ∧
    ∃ (N : Num V) (F : Data M.toHeadData (n+2) N) (B : Finset U) (S : Schedule F B 5),
      ∀ p q, p < q → ∃ h, Mem V h (F.L (S.start q)) ∧ Valid V φ D.d (time D p) h := by
  let H := M.toHeadData
  obtain ⟨B,md,r⟩ := support H low D.d
  obtain ⟨N,F,⟨S⟩⟩ := clock M B
  let L := layout D S
  have o := D.grid.2.2.1
  have done (i) (mi : Mem V i D.d) : L.Done φ i := by
    by_contra no
    obtain ⟨s,ms,b,j⟩ := minimal H o (L.done_def low).neg ⟨i,mi,no⟩
    exact b (L.extend o md r ms fun t l => not_not.mp (j t l))
  obtain ⟨g,v,c⟩ := finish H o low (F.trans _ (.inl (F.stage _ L.last).2)) fun i mi => by
    obtain ⟨_,_,q,w⟩ := done i mi
    exact w _ L.last (L.room q)
  refine ⟨g,v,c,N,F,B,S,fun p q l => ?_⟩
  obtain ⟨i,_,a,w⟩ := done _ (inside D p)
  have b : matchRow D S (time D q) (S.index q) :=
    ⟨_,_,entry D q,(row_iff ..).mpr (S.entry q)⟩
  exact w _ (S.inside q) (L.strict (earlier D l) a b)

end
end R5WRegister
