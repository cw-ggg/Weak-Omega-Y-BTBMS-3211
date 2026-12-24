import R5WClockPrice
import R5WDescentNames
import R5WLogicBuild
import OneYTruth.Gap.RowGraph

/-! Use the very same grid ordinals for the bottom requests and all cuts. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock R5WDescent R5WLogic
open BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {Z : Num V} (D : PacketTower.Data H (n+2) Z) {Γ : Set (X → U)}

def addr (e : Event H n) := RowRec.pack H (n+2) (fun i => digits e i)

theorem find (e : Event H n) : ∃ i, Mem V i D.d ∧ Index.Row V D.f Z.val (addr e) i := by
  obtain ⟨x,i,m,p,q⟩ := D.rank Z.val (.inr rfl)
    (show GridFormula.Word V (List.replicate (n+2) H.height) (addr e) from RowRec.pack_word _)
  exact ⟨i,m,(row_iff ..).mpr ⟨x,p,q⟩⟩

def tickAt (e : Event H n) := (find D e).choose

theorem tick_mem (e : Event H n) : Mem V (tickAt D e) D.d := (find D e).choose_spec.1

theorem tick_row (e : Event H n) : Index.Row V D.f Z.val (addr e) (tickAt D e) :=
  (find D e).choose_spec.2

theorem tick_lt {e f : Event H n} (l : e < f) : Mem V (tickAt D e) (tickAt D f) :=
  (grid_lt D (tick_row D e) (tick_row D f)).mpr (packed_lt (digits_strict l))

theorem tick_iff {e f : Event H n} : Mem V (tickAt D e) (tickAt D f) ↔ e < f := by
  refine ⟨fun h => ?_,tick_lt D⟩
  rcases lt_trichotomy e f with l|rfl|l
  · exact l
  · exact (irreflexive H _ h).elim
  exact (irreflexive H _ (D.grid.2.2.1.2 _ (tick_mem D e) _ (tick_lt D l) _ h)).elim

theorem tick_def {e : X → Event H n} (p : ∀ i, Point H Γ (fun x => digits (e x) i))
    {t : X → U} (a : Term Γ t) : Def V Γ (fun x => tickAt D (e x) = t x) := by
  obtain ⟨r,h⟩ := PacketTower.parts H D.f
  let point := fun x => (HeadBackground.base H).pair Z.val (addr (e x))
  have g : RowRec.GraphOf V Γ point := RowRec.cons_graph H (Term.const _)
    (RowRec.pack_graph (f := fun x i => digits (e x) i) p)
  apply (PacketTower.exists_mem (Term.const r) ((g _ (Map.fst Γ id) _ (Term.snd _ id)).and
    (Def.entry (Term.const D.f) (Term.snd _ id) (a.fst id)))).congr
  intro x
  obtain ⟨z,p,b⟩ := (row_iff ..).mp (tick_row D (e x))
  obtain rfl : z = point x := (HeadBackground.base H).pair_eq p
  change (∃ y, Mem V y r ∧ point x = y ∧ Graph.Entry V D.f y (t x)) ↔ _
  constructor
  · rintro ⟨_,_,rfl,q⟩
    obtain ⟨_,_,u⟩ := D.grid.2.2.2.2.1 _ ⟨_,_,p,.inr rfl,RowRec.pack_word _⟩
    exact (u _ b).trans (u _ q).symm
  intro eq
  rw [← eq]
  exact ⟨_,(h _ b.choose_spec.1 _ _ b.choose_spec.2).1,rfl,b⟩

/-- Each old request has one and the same later issuing slot, uniformly in
all cuts, even when its mother sequence is internally nonstandard. -/
theorem issue_schedule (M : Model true (n+1) V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} {g : Old V}
    (rep : Represents M.toHeadData g d) (b : O M.toHeadData) :
    ∃ a, Issued M.toHeadData a g ∧ b < a ∧
      ∀ {Z : Num V} (D : PacketTower.Data M.toHeadData (n+2) Z) (c : Cut M.toHeadData n),
      let atCut := fun u => tickAt D (toLex (c,u))
      Mem V (atCut (prepare _)) (atCut (issue a)) ∧ Mem V (atCut (issue a)) (atCut (merge _)) ∧
      ∀ i j t, s.atSlot (d i) j t → Mem V (atCut (issue t)) (atCut (issue a)) := by
  obtain ⟨a,p,k,h⟩ := issueAbove M names s rep b
  refine ⟨a,p,k,fun D c => ?_⟩
  exact ⟨tick_lt D (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,prepare_lt a⟩)),
    tick_lt D (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,issue_lt a⟩)),fun i j t l =>
    tick_lt D (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,issue_strict (h i j t l)⟩))⟩

/-- Restriction of the actual recursion graph. The rule may read the earlier
bits of every event, positively or negatively. Other physical cells still exist. -/
theorem run (M : Model true (n+1) V) :
    ∃ (Z : Num V) (D : PacketTower.Data M.toHeadData (n+2) Z), Index.Zero V Z.val ∧
      ∀ φ : Rule V, Low V φ → ∃ g, Clean V D.d g ∧ Valid V φ D.d D.d g ∧
        ∀ (e : Event M.toHeadData n) (x : Old V),
        (view V g (tickAt D e) x ↔ φ (prior V (view V g) (tickAt D e)) (tickAt D e) x) ∧
        ∀ f, prior V (view V g) (tickAt D e) (tickAt D f) x ↔
          f < e ∧ view V g (tickAt D f) x := by
  obtain ⟨Z,D,zero,h⟩ := whole_row M
  refine ⟨Z,D,zero,fun φ p => ?_⟩
  obtain ⟨g,valid,clean⟩ := h φ p
  refine ⟨g,clean,valid,fun e x => ⟨valid _ (tick_mem D e) (.inl (tick_mem D e)) x,?_⟩⟩
  exact fun _ => and_congr_left' (tick_iff D)

/-- Three actual successor levels suffice to write a valid bit table. The
first two form pairs, the third separates the new graph. This works even
at the last scheduled cell, and the resulting table is visible at all later cells. -/
theorem write_budget (M : Model true (n+1) V) {φ : Rule V} (low : Low V φ)
    {d : U} (ord : Head.Ord V d) :
    ∃ (N : Num V) (E : PacketTower.Data M.toHeadData (n+2) N) (P : Finset U)
      (S : Schedule E P 5), ∀ p i, Mem V i d →
        (∀ t, Mem V t i → ∃ g, Mem V g (E.L (S.start p)) ∧ Valid V φ d t g) →
        ∃ a b c g, Levels.Before V (S.start p) a ∧ Levels.Before V a b ∧
          Levels.Before V b c ∧ S.Room p c ∧ Mem V g (E.L c) ∧ Valid V φ d i g ∧
          ∀ q, p < q → Mem V g (E.L (S.start q)) := by
  let H := M.toHeadData
  obtain ⟨P,md,r⟩ := support H low d
  obtain ⟨N,E,⟨S⟩⟩ := clock M P
  refine ⟨N,E,P,S,fun p i mi past => ?_⟩
  let u := E.L (S.start p)
  obtain ⟨a,ma,sa,f⟩ := S.more (S.initial p)
  obtain ⟨b,mb,sb,h⟩ := S.more ma
  obtain ⟨c,mc,sc,_⟩ := S.more mb
  have top := (E.stage _ S.last).2
  have below := fun x (m : Mem V x (E.start S.stop)) => E.run.1.1 _ top _ m
  have inc (z) (hz : Mem V z u) := h.sub H (f.sub H hz)
  obtain ⟨v,t,_,test⟩ := E.truth (.inl (below _ mb.1))
  have carrier := E.contains (S.inside p)
  obtain ⟨g,m,e⟩ := r u _ _ _ _ (E.trans _ (.inl (below _ mb.1)))
    (fun z hz => inc z (S.params p z hz)) (h.sub H (f.level H carrier)) test
    (E.defn (.inl (below _ mc.1)) sc test)
  refine ⟨a,b,c,g,sa,sb,sc,mc,m,validate H ord mi past ?_,fun q l =>
    E.nested _ _ (mc.2 q l) (.inl (E.stage _ (S.inside q)).2) _ m⟩
  intro j mj x
  constructor
  · rintro ⟨z,hz,q⟩
    obtain ⟨_,_,_,y,w,k⟩ := (e z).mp hz
    obtain ⟨rfl,eq⟩ := w.injective q
    obtain rfl : y = x := Subtype.ext eq
    exact k
  intro k
  have tr := E.trans _ (.inl (E.stage _ (S.inside p)).2)
  obtain ⟨z,mz,q⟩ := f.pair h (tr _ (S.params p d md) _ mj)
    (tr _ carrier _ ((H.old _).mp x.property))
  exact ⟨z,(e z).mpr ⟨mz,j,mj,x,q,k⟩,q⟩

end
end R5WClock
