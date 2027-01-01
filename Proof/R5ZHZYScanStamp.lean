import R5ZHZYScanCursor
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYScan.Times
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WModelReview OneY.PairPTO.ACA
open R5ZHZYCover.Price.Shape
open R5WChart (Rows Longer)
noncomputable section
variable {U Y K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {m b : ℕ} {B : Rows H} {c : B.Occ → Block m b (O H)} {Γ : Set (Y → U)}

/-- 外界只编码裸位、实际付价的字位及三个端点。 -/
structure Chart (c : B.Occ → Block m b (O H)) where
  stamp : Time H m b → U
  bound : U
  inside : ∀ e : Cut c, Mem V (stamp e.val) bound
  lt : ∀ e f : Cut c, Mem V (stamp e.val) (stamp f.val) ↔ e < f
  empty : ∀ {X : Type} {Δ : Set (X → U)} (s : Bool) (i : X → Num V) (y : X → U),
    Eval V Δ mark (fun z => HeadClock.cast H (i z)) → Term Δ y →
    Def V Δ (fun z => stamp (bareAt H (i z) s) = y z)
  paid : ∀ {X : Type} {Δ : Set (X → U)} (s : Bool) (x : X → B.Occ) (y : X → U),
    Term Δ (fun z => (B.ticket (x z)).val) → Term Δ y →
    Def V Δ (fun z => stamp (bill (c (x z)) s) = y z)

namespace Chart
variable (D : Chart c)
def code (e : Cut c) := D.stamp e.val

theorem image : ∃ s, ∀ u, Mem V u s ↔ ∃ e, D.code e = u := by
  let T := {u : U // Mem V u D.bound}
  let k := fun x : T => x.val
  have v : Term {k} k := .inl rfl
  have one (e) := Def.eq (V := V) (Term.const (D.code e)) v
  have bareRead : Def V {k} (fun y => ∃ i, Longer H i ∧ ∃ s, D.stamp (bareAt H i s) = k y) := by
    have l : Def V (up {k} nat) (fun z => Longer H z.2) :=
      Def.mem (Term.const (num H 1).val) (Term.snd _ _)
    refine (l.and (Def.any (p := fun s z => D.stamp (bareAt H z.2 s) = k z.1) H.height ?_)).ex (numbers H)
    exact fun s => D.empty s Prod.snd _ (eq_mark (x := fun z : (T × Num V) × O H => HeadClock.cast H z.1.2)
      (y := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)) (v.fst _)
  have priced : Def V {k} (fun y => ∃ x s, D.stamp (bill (c x) s) = k y) := by
    refine (Def.any (Γ := up {k} (fun x => (B.ticket x).val))
      (p := fun s z => D.stamp (bill (c z.2) s) = k z.1) H.height ?_).ex B.bounded.choose_spec
    exact fun s => D.paid s Prod.snd _ (Term.snd _ _) (v.fst _)
  have p : Def V {k} (fun y => ∃ e, D.code e = k y) := by
    refine ((one (first c)).or (bareRead.or ((one (middle c)).or (priced.or (one (last c)))))).congr ?_
    intro y
    constructor
    · rintro (a|⟨i,h,s,a⟩|a|⟨x,s,a⟩|a)
      · exact ⟨first c,a⟩
      · exact ⟨bare c i h s,a⟩
      · exact ⟨middle c,a⟩
      · exact ⟨Times.paid c x s,a⟩
      exact ⟨last c,a⟩
    rintro ⟨e,a⟩
    rcases cases_cut c e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
    · exact .inl a
    · exact .inr (.inl ⟨i,h,s,a⟩)
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr (.inl ⟨x,s,a⟩)))
    exact .inr (.inr (.inr (.inr a)))
  obtain ⟨s,sub,eq⟩ := p.separate H D.bound fun u => u.property
  refine ⟨s,fun u => ⟨fun t => (eq ⟨u,sub _ t⟩).mp t,?_⟩⟩
  rintro ⟨e,rfl⟩
  exact (eq ⟨_,D.inside e⟩).mpr ⟨e,rfl⟩

def events : Events V (Cut c) where
  code := D.code
  bound := D.image.choose
  cover := D.image.choose_spec
  order := by
    have t : Term {D.code} D.code := .inl rfl
    exact (Def.mem (Term.snd _ _) (t.fst _)).neg.congr fun z =>
      (not_congr (D.lt z.2 z.1)).trans not_lt

theorem injective : Function.Injective D.code := by
  intro e f h
  apply le_antisymm <;> apply le_of_not_gt <;> intro l
  · have a : Mem V (D.code f) (D.code e) := (D.lt f e).mpr l
    rw [h] at a
    exact irreflexive H _ a
  have a : Mem V (D.code e) (D.code f) := (D.lt e f).mpr l
  rw [h] at a
  exact irreflexive H _ a

theorem bare_read {i : Y → Num V} {e : Y → Cut c} (a : Term Γ (fun y => nat (i y)))
    (b : Term Γ (fun y => D.code (e y))) : Def V Γ (fun y => bareDue c (i y) = e y) := by
  have v : Eval V Γ mark (fun y => HeadClock.cast H (bump H (i y))) := by
    simp only [bump_cast]
    exact HullTriangle.next_def (x := fun z => HeadClock.cast H (i z.1)) (a.fst mark) (Term.snd _ _)
  have m : Def V Γ (fun y => Longer H (bump H (i y))) :=
    v.bind (bounded H) (S := fun z => HeadClock.cast H (num H 1) < z.2)
      (Def.mem (Term.const (num H 1).val) (Term.snd _ _))
  have t := D.empty true (fun y => bump H (i y)) _ v b
  have z := Def.eq (V := V) (Term.const (D.code (first c))) b
  apply ((m.and t).or (m.neg.and z)).congr
  intro y
  rw [← D.injective.eq_iff (a := bareDue c (i y)) (b := e y)]
  unfold bareDue
  split <;> rename_i h
  · rw [or_iff_left (fun a => a.1 h),and_iff_right h];rfl
  rw [or_iff_right (fun a => h a.1),and_iff_right h]
theorem graph {r : Y → Old V} {i : Y → Num V} {e : Y → Cut c}
    (a : Term Γ (fun y => old (r y))) (b : Term Γ (fun y => nat (i y)))
    (k : Term Γ (fun y => D.code (e y))) :
    letI := numOrder H
    Def V Γ (fun y => i y < B.len (r y) ∧ due c (r y) (i y) = e y) := by
  letI := numOrder H
  let ticket := fun z => (B.ticket z).val
  have tags : Def V (up Γ ticket) (fun z => NameCode.pair H (r z.1) (OldInduction.old H (i z.1)) = B.ticket z.2) :=
    Rows.pair_def (Γ := up Γ ticket) (r := fun z => r z.1) (i := fun z => i z.1) (z := fun z => B.ticket z.2)
      (Term.snd _ _) (a.fst _) (b.fst _)
  have compares := D.paid (Δ := up Γ ticket) true Prod.snd _ (Term.snd _ _) (k.fst _)
  have below := (Eval.number H (a := i) b).num_lt (B.lengths.comp r (by rintro _ rfl; exact a))
  have bare := D.bare_read (i := i) (e := e) b k
  have pos := B.active_def (r := r) (i := i) a b
  apply (below.and (((tags.and compares).ex B.bounded.choose_spec).or (pos.neg.and bare))).congr
  intro y
  refine and_congr Iff.rfl ?_
  constructor
  · rintro (⟨⟨⟨s,j⟩,ok⟩,eq,d⟩|⟨no,k⟩)
    · obtain ⟨m,n⟩ := NameCode.pair_inj eq
      change r y = s at m
      obtain rfl : i y = j := OldInduction.old_inj H n
      subst s
      unfold due
      rw [dif_pos ok]
      exact D.injective d
    unfold due
    rw [dif_neg no]
    exact k
  unfold due
  split <;> rename_i h
  · exact fun d => .inl ⟨⟨(r y,i y),h⟩,rfl,congrArg D.code d⟩
  exact fun d => .inr ⟨h,d⟩

def layout : Layout c where
  events := D.events
  stamp := D.lt
  graph := by
    have t : Term {old} (old (V := V)) := .inl rfl
    exact D.graph (Γ := up (up {old (V := V)} (nat (V := V))) D.code) (r := fun z => z.1.1)
      (i := fun z => z.1.2) (e := Prod.snd) ((t.fst _).fst _) ((Term.snd _ _).fst _) (Term.snd _ _)
end Chart
end
end R5ZHZYScan.Times
