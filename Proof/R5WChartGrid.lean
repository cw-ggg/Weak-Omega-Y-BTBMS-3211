import R5WChartBase

/-! Read both directions of the actual preparation stamp. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WClock
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {Γ : Set (Y → U)} (P : Source H n X) (D : Five H (n+2))

/-- No separation on the unbounded union of old record pools. -/
theorem search (φ : Y → Address H n → Prop)
    (small : ∀ {Z : Type} {Δ : Set (Z → U)} (π : Z → Y), Map Δ Γ π →
      ∀ j b (v : Z → Key H n), (∀ i, Eval V Δ mark (fun z => v z i)) →
        Def V Δ (fun z => φ (π z) (site j (v z) b))) :
    Def V Γ (fun y => ∃ e : Event P, φ y e.val) := by
  have one (j) : Def V Γ (fun y => φ y (single H n j)) := by
    refine small id (by exact fun _ h => .inl h) j false (fun _ => toLex fun _ => zero H) ?_
    exact fun _ => eq_mark (x := fun _ => zero H) (y := Prod.snd) (Term.const _) (Term.snd _ _)
  have bareRead : Def V Γ (fun y => ∃ k, Longer H k ∧ ∃ b, φ y (site 1 (bare H n k) b)) := by
    have l : Def V (up Γ nat) (fun z => Longer H z.2) :=
      Def.mem (Term.const (num H 1).val) (Term.snd _ _)
    refine (l.and (Def.any (p := fun b z => φ z.1 (site 1 (bare H n z.2) b)) H.height (fun b => ?_))).ex (numbers H)
    refine small Prod.fst (Map.fst Γ nat) 1 b (fun z => bare H n z.2) ?_
    exact fun _ => eq_mark (x := fun z : (Y × Num V) × O H => HeadClock.cast H z.1.2) (y := Prod.snd)
      ((Term.snd _ _).fst _) (Term.snd _ _)
  have priced : Def V Γ (fun y => ∃ x b, φ y (site 3 (P.key x) b)) := by
    refine (Def.any (Γ := up Γ P.code) (p := fun b z => φ z.1 (site 3 (P.key z.2) b)) H.height (fun b => ?_)).ex P.cover
    refine small Prod.fst (Map.fst Γ P.code) 3 b (fun z => P.key z.2) ?_
    exact fun i => (P.read i).comp Prod.snd (by rintro _ rfl; exact Term.snd _ _)
  apply ((one 0).or (bareRead.or ((one 2).or (priced.or (one 4))))).congr
  intro y
  constructor
  · rintro (a|⟨k,h,b,a⟩|a|⟨x,b,a⟩|a)
    · exact ⟨first P,a⟩
    · exact ⟨empty P k h b,a⟩
    · exact ⟨middle P,a⟩
    · exact ⟨paid P x b,a⟩
    exact ⟨last P,a⟩
  rintro ⟨e,a⟩
  rcases cases_event P e with rfl|⟨k,h,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact .inl a
  · exact .inr (.inl ⟨k,h,b,a⟩)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl ⟨x,b,a⟩)))
  exact .inr (.inr (.inr (.inr a)))

def atSite (a : Address H n) : Pos H (n+2) 5 :=
  R5WClock.place (toLex ((ofLex a).1,toLex ((ofLex a).2,prepare H)))

theorem atSite_strict : StrictMono (atSite (H := H) (n := n)) := by
  intro a b l
  apply place_strict
  exact Prod.Lex.lt_iff.mpr ((Prod.Lex.lt_iff.mp l).imp id fun t =>
    ⟨t.1,Prod.Lex.lt_iff.mpr (.inl t.2)⟩)

def stamp (a : Address H n) := time D (atSite a)

theorem stamp_iff {a b : Address H n} : Mem V (stamp D a) (stamp D b) ↔ a < b :=
  (time_iff D).trans atSite_strict.lt_iff_lt

theorem stamp_inj : Function.Injective (stamp D) := by
  intro a b e
  have eq := (stamp_iff D (a := a) (b := b))
  have ne := (stamp_iff D (a := b) (b := a))
  rw [e,stamp_iff] at eq ne
  exact le_antisymm (le_of_not_gt (mt ne.mpr (lt_irrefl _))) (le_of_not_gt (mt eq.mpr (lt_irrefl _)))

theorem stamp_def (j : Fin 5) (b : Bool) (v : Y → Key H n)
    (r : ∀ i, Eval V Γ mark (fun y => v y i)) {u : Y → U} (t : Term Γ u) :
    Def V Γ (fun y => stamp D (site j (v y) b) = u y) := by
  let f := fun y => atSite (site j (v y) b)
  have d (i) : Point H Γ (fun y => (ofLex (f y)).2 i) := by
    cases i using Fin.lastCases with
    | last => simpa only [f,atSite,site,R5WClock.place,digits,ofLex_toLex,Pi.toLex_apply,Fin.snoc_last]
        using (Eval.constAxis (Γ := Γ) (slotDigit H (prepare H)))
    | cast i =>
      by_cases eq : i = Fin.last n
      · simpa only [f,atSite,site,R5WClock.place,digits,ofLex_toLex,Pi.toLex_apply,Fin.snoc_castSucc,
          cutDigits,if_pos eq] using old_point (side_eval b (r i))
      simpa only [f,atSite,site,R5WClock.place,digits,ofLex_toLex,Pi.toLex_apply,Fin.snoc_castSucc,
        cutDigits,if_neg eq] using old_point (r i)
  obtain ⟨a,h⟩ := PacketTower.parts H D.f
  let point := fun y => (HeadBackground.base H).pair (rowNum H j) (word (f y))
  have graph : RowRec.GraphOf V Γ point := RowRec.cons_graph H (Term.const _)
    (RowRec.pack_graph (f := fun y i => (ofLex (f y)).2 i) d)
  apply (PacketTower.exists_mem (Term.const a) ((graph _ (Map.fst Γ id) _ (Term.snd _ id)).and
    (Def.entry (Term.const D.f) (Term.snd _ _) (t.fst id)))).congr
  intro y
  obtain ⟨x,q,w⟩ := (R5WLogic.row_iff ..).mp (entry D (f y))
  obtain rfl : x = point y := (HeadBackground.base H).pair_eq q
  change (∃ z, Mem V z a ∧ point y = z ∧ Graph.Entry V D.f z (u y)) ↔ _
  constructor
  · rintro ⟨_,_,rfl,m⟩
    exact row_unique D (entry D (f y)) ((R5WLogic.row_iff ..).mpr ⟨_,q,m⟩)
  intro k
  rw [← k]
  exact ⟨_,(h _ w.choose_spec.1 _ _ w.choose_spec.2).1,rfl,w⟩

def code (e : Event P) := stamp D e.val

theorem bounded_code : ∃ s, ∀ u, Mem V u s ↔ ∃ e, code P D e = u := by
  let T := {u : U // Mem V u D.d}
  let k := fun x : T => x.val
  have p : Def V {k} (fun x => ∃ e, code P D e = x.val) := by
    apply search P (Γ := {k}) (fun x : T => fun a => stamp D a = x.val)
    intro Z Δ π m j b v r
    exact stamp_def D j b v r (m.term (.inl rfl : Term {k} k))
  obtain ⟨s,sub,eq⟩ := p.separate H D.d fun u => u.property
  refine ⟨s,fun u => ⟨fun t => (eq ⟨u,sub _ t⟩).mp t,?_⟩⟩
  rintro ⟨e,rfl⟩
  exact (eq ⟨_,inside D _⟩).mpr ⟨e,rfl⟩

def events : Events V (Event P) where
  code := code P D
  bound := (bounded_code P D).choose
  cover := (bounded_code P D).choose_spec
  order := by
    have t : Term {code P D} (code P D) := .inl rfl
    exact (Def.mem (Term.snd _ _) (t.fst _)).neg.congr fun z =>
      (not_congr (stamp_iff D (a := z.2.val) (b := z.1.val))).trans not_lt

theorem stamped : Stamped (events P D) := fun _ _ => stamp_iff D

theorem via {e : Y → Event P} (t : Term Γ ((events P D).code ∘ e)) (φ : Y → Address H n → Prop)
    (small : ∀ {Z : Type} {Δ : Set (Z → U)} (π : Z → Y), Map Δ Γ π →
      ∀ j b (v : Z → Key H n), (∀ i, Eval V Δ mark (fun z => v z i)) →
        Def V Δ (fun z => φ (π z) (site j (v z) b))) : Def V Γ (fun y => φ y (e y).val) := by
  apply (search P (Γ := Γ) (fun y a => stamp D a = stamp D (e y).val ∧ φ y a)
    (fun π m j b v r => (stamp_def D j b v r (m.term t)).and (small π m j b v r))).congr
  intro y
  exact ⟨fun ⟨_,a,h⟩ => stamp_inj D a ▸ h,fun h => ⟨e y,rfl,h⟩⟩

theorem row_def (j) : Def V {(events P D).code} (fun e => row P e = j) := by
  apply via P D (e := id) (Γ := {(events P D).code}) (.inl rfl) (fun _ a => (ofLex a).1 = j)
  exact fun _ _ r _ _ _ => Def.constProp H.height (r = j)

theorem side_def (b) : Def V {(events P D).code} (fun e => side P e = b) := by
  apply via P D (e := id) (Γ := {(events P D).code}) (.inl rfl) (fun _ a => (ofLex (ofLex a).2).2 = b)
  exact fun _ _ _ c _ _ => Def.constProp H.height (c = b)

theorem key_eval (i) : Eval V {(events P D).code} mark (fun e => key P e i) := by
  let c := (events P D).code
  have t : Term {c} c := .inl rfl
  apply via P D (e := Prod.fst) (t.fst mark) (fun z a => (ofLex (ofLex a).2).1 i = z.2)
  intro Z Δ π m j b v r
  apply Def.comp (r i) (fun z => (z,(π z).2))
  rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
  · exact m.term (Term.snd _ _)
  exact .inl h

def chart : Chart (events P D) H n :=
  Chart.ofKey (row P) (key P) (side P) (fun _ _ lt => lt)
    (row_def P D) (side_def P D) (key_eval P D)

theorem prepare_eq (e) : (chart P D).tick D e (prepare H) = (events P D).code e := rfl

end
end R5WChart
