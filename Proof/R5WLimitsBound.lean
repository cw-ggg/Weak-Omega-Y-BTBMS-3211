import R5WLimitsChart

/-! Countable cofinal sampling at a bounded, genuinely varying coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

def Covers (H : HeadData V) (c : E → O H) (r : Old V) (k : Num V) (e : E) :=
  letI := numOrder H
  ∀ z, ∀ j, j < k → At H r j (obj H (c z)) → c z ≤ c e

theorem cover_def {c : E → O H} (w : Eval V {C.code} mark c) (r : Old V) :
    Def V (up {nat} C.code) (fun z => Covers H c r z.1 z.2) := by
  letI := numOrder H
  have t : Term {nat} (nat (V := V)) := .inl rfl
  refine Def.all (S := fun z : (Num V × E) × E => ∀ j, j < z.1.1 →
    At H r j (obj H (c z.2)) → c z.2 ≤ c z.1.2) ?_ C.cover
  refine allNum H ?_
  intro X Γ π m j a
  have left : Eval V Γ mark (fun x => c (π x).2) := by
    apply w.comp (fun x => (π x).2)
    rintro _ rfl
    exact m.term (Term.snd _ _)
  have right : Eval V Γ mark (fun x => c (π x).1.2) := by
    apply w.comp (fun x => (π x).1.2)
    rintro _ rfl
    exact m.term ((Term.snd _ _).fst _)
  refine (Def.mem a (m.term ((t.fst _).fst _))).imp ?_
  refine left.bind (bounded H) (S := fun z => At H r (j z.1) (obj H z.2) → z.2 ≤ c (π z.1).1.2) ?_
  refine (at_def H (g := fun _ => r) (j := j ∘ Prod.fst) (r := fun z => obj H z.2)
    (Term.const _) (a.fst mark) (Term.snd _ _)).imp ?_
  exact (right.fst mark).bind (bounded H) (S := fun z => z.1.2 ≤ z.2)
    (le_mark (x := fun z : (X × O H) × O H => z.1.2) (y := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _))

/-- Read the first event satisfying each of a family of bounded tests. -/
theorem first_events (H : HeadData V) (m : Stamped C) {Q : Num V → E → Prop}
    (w : Def V (up {nat} C.code) (fun z => Q z.1 z.2)) (each : ∀ i, ∃ e, Q i e) :
    ∃ p, Eval V {nat} C.code p ∧ (∀ i, Q i (p i)) ∧ ∀ i e, Q i e → p i ≤ e := by
  have t : Term {nat} (nat (V := V)) := .inl rfl
  have least (i) : ∃ e, Q i e ∧ ∀ j, Q i j → e ≤ j := by
    have test : Def V {C.code} (Q i) := by
      apply w.comp (fun e => (i,e))
      rintro _ (rfl|⟨⟨g,hg⟩,rfl⟩)
      · exact .inl rfl
      obtain rfl : g = nat := hg
      exact Term.const i.val
    obtain ⟨a,s,k⟩ := test.separate H C.bound fun x => (C.cover _).mpr ⟨x,rfl⟩
    obtain ⟨x,hx⟩ := each i
    obtain ⟨j,l,no⟩ := regular H a ⟨_,(k _).mpr hx⟩
    obtain ⟨y,rfl⟩ := (C.cover _).mp (s _ l)
    exact ⟨y,(k _).mp l,fun e v => le_of_not_gt fun gt => no _ ((m _ _).mpr gt) ((k _).mpr v)⟩
  choose p good low using least
  have test : Def V (up (up {nat} C.code) C.code) (fun z => Q z.1.1 z.2) := by
    apply w.comp (fun z : (Num V × E) × E => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨g,hg⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : g = nat := hg
    exact (t.fst _).fst _
  have le := C.le (g := fun z : (Num V × E) × E => z.1.2) (h := Prod.snd)
    ((Term.snd {nat (V := V)} C.code).fst C.code) (Term.snd _ _)
  refine ⟨p,?_,good,low⟩
  apply (w.and ((test.imp le).all C.cover)).congr
  rintro ⟨i,e⟩
  exact ⟨fun q => le_antisymm (low i _ q.1) (q.2 _ (good i)),by rintro h; dsimp at h; subst e; exact ⟨good _,low _⟩⟩

/-- The enumeration in the head need not respect the order of the
coordinate. Bound the attained values of every internal finite prefix. -/
theorem bounded_sample [Nonempty E] (m : Stamped C) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (c : E → O M.toHeadData) (w : Eval V {C.code} mark c) (mono : Monotone c)
    (vary : ∀ x, ∃ y, c x < c y) (bound : ∃ a, ∀ x, c x ≤ a) :
    letI := numOrder M.toHeadData
    ∃ p : Num V → E, Eval V {nat} C.code p ∧ Monotone p ∧ ∀ e, ∃ k, ∀ i, k ≤ i → e ≤ p i := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨a,ha⟩ := bound
  let b := obj H (HeadClock.next H a)
  have small (e) : Mem (part V) (obj H (c e)) b := (ha e).trans_lt (lt_next H _)
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨r,f,q⟩ := M.hc (NatPlus.wObj H) ((M.nameOmega _).mpr rfl) b ⟨_,small e⟩
  have each : ∀ k, ∃ u, Covers H c r k u := by
    apply names.frame.induction _ (((cover_def w r).ex C.cover).reals H)
    intro i ih
    rcases h.pred i with rfl|⟨j,rfl⟩
    · exact ⟨e,fun _ l lt => (h.zero l ((h.agree _ _).mpr lt)).elim⟩
    obtain ⟨u,p⟩ := ih j ((h.agree _ _).mpr (h.step j))
    have more : ∃ v, ∀ z, At H r j (obj H (c z)) → c z ≤ c v := by
      by_cases ne : ∃ z, At H r j (obj H (c z))
      · obtain ⟨v,t⟩ := ne
        exact ⟨v,fun _ s => (obj_inj H (f.single s t)).le⟩
      exact ⟨e,fun z s => (ne ⟨z,s⟩).elim⟩
    obtain ⟨v,t⟩ := more
    refine ⟨max u v,fun z l lt m => ?_⟩
    rcases ((h.lt_succ _ _).mp lt).eq_or_lt with rfl|l
    · exact (t z m).trans (mono (le_max_right ..))
    exact (p _ _ l m).trans (mono (le_max_left ..))
  obtain ⟨p,read,v,low⟩ := first_events H m (Q := Covers H c r) (cover_def w r) each
  refine ⟨p,read,fun i j le => low _ _ (fun z k l t => v j z k (l.trans_le le) t),fun x => ?_⟩
  obtain ⟨y,lt⟩ := vary x
  obtain ⟨j,t⟩ := (q _).mp (small y)
  obtain ⟨i,rfl⟩ := NatPlus.numbers H j (f.domain t)
  refine ⟨A.S i,fun l u => ?_⟩
  exact le_of_not_gt fun r => (lt.trans_le (v l y i ((h.step i).trans_le u) t)).not_ge (mono r.le)
end R5WLimits
