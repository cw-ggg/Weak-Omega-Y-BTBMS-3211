import R5WDescentPool

/-! Local post-cut tests for a full fibre, including nonstandard row lengths. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}

abbrev Label (H : HeadData V) := WithBot (O H)
abbrev Fibre (H : HeadData V) (K S : Type) := Table (Old V) (Label H) K S

/-- A minimum among the new names of a single old column. -/
theorem nameMin {d : Num V → Old V} (adm : Admissible H d) (name : Old V → Label H)
    (small : Def V (up {old} (mark (H := H))) (fun z => name z.1 = ↑z.2)) :
    ∃ j, ∀ k, name (d j) ≤ name (d k) := by
  by_cases b : ∃ i, name (d i) = ⊥
  · obtain ⟨i,e⟩ := b
    exact ⟨i,fun _ => e.le.trans bot_le⟩
  obtain ⟨_,rep⟩ := adm
  have vals (i) : ∃ a : O H, name (d i) = ↑a :=
    WithBot.ne_bot_iff_exists.mp (fun e => b ⟨i,e⟩) |>.imp fun _ => Eq.symm
  have q : Def V {mark} (fun a : O H => ∃ i, name (d i) = ↑a) := by
    have get : Eval V (up {mark (H := H)} nat) old (fun z => d z.2) :=
      rep.eval (n := Prod.snd) (Term.snd _ _)
    refine Def.ex (S := fun z : O H × Num V => name (d z.2) = ↑z.1) ?_ (numbers H)
    refine get.bind (olds H) (S := fun z => name z.2 = ↑z.1.1) ?_
    apply small.comp (fun z : (O H × Num V) × Old V => (z.2,z.1.1))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact ((show Term {mark} (mark (H := H)) from .inl rfl).fst nat).fst old
    obtain rfl : j = old := hj
    exact Term.snd _ _
  let n := (BareNumbers.numbers H).zero
  obtain ⟨a,ea⟩ := vals n
  obtain ⟨c,⟨j,ej⟩,mn⟩ := least_ord q ⟨a,n,ea⟩
  refine ⟨j,fun k => ?_⟩
  obtain ⟨t,et⟩ := vals k
  rw [ej,et,WithBot.coe_le_coe]
  exact le_of_not_gt fun lt => mn t lt ⟨k,et⟩

/-- Only pairwise order preservation in the old fibre is required. -/
structure Shift (B T : Fibre H K S) (a : Label H) : Prop where
  low : Def V (up {old} (mark (H := H))) (fun z => T.name z.1 = ↑z.2)
  weak : ∀ r, T.member r → B.name r = a → T.name r ≤ a
  strict : ∀ r s, T.member r → T.member s → B.name r = a → B.name s = a →
    B.key r < B.key s → T.key r < T.key s
  first : ∀ r s, T.member r → T.member s → T.key r < T.key s → T.name r ≤ T.name s

theorem Shift.moved {B T : Fibre H K S} {a : Label H} (w : Shift B T a)
    (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ {D : Tails (Num V) (Old V)}, D.admissible = Admissible H →
    ∀ {d}, B.candidate D a d → (∀ j, T.member (d j)) → T.Moved D a d := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm d pre mem
  have label (j) := (pre.2.1 j).2
  have lt : StrictAnti (T.key ∘ d) :=
    fun {_ _} l => w.strict _ _ (mem _) (mem _) (label _) (label _) (pre.2.2 l)
  refine ⟨pre.1,mem,lt,fun j => w.weak _ (mem j) (label j),?_,
    nameMin (d := d) (by rw [← adm]; exact pre.1) T.name w.low⟩
  intro i j ij
  rcases ij.eq_or_lt with rfl|l
  · exact le_rfl
  exact w.first _ _ (mem _) (mem _) (lt l)

/-- Cuts affect only the cursor. `hit` is for consumed slots alone, so a
left cut at a limit does not have to consume its own equality case. -/
structure Cursors (H : HeadData V) (T : E → Fibre H K S) where
  cut : E → Old V → Num V
  mono : letI := numOrder H
    ∀ r g t, g ≤ t → (T t).member r → cut g r ≤ cut t r
  hit : letI := numOrder H
    ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    ∀ r, (T t).member r → ∀ j, j < cut t r → ∃ g, g < t ∧ j < cut g r
  read : ∀ g t, g ≤ t → ∀ r, (T t).member r → cut g r = cut t r →
    (T g).name r = (T t).name r ∧ (T g).key r = (T t).key r

/-- The carrier is the intersection of all earlier outputs. -/
structure Carrier (T : E → Fibre H K S) where
  chosen : E → Old V → Prop
  subset : ∀ e r, chosen e r → (T e).member r
  earlier : ∀ e r, (T e).member r → ∀ g, g < e → chosen g r
  full : ∀ e, Nonempty (Set.Iio e) → ∀ r, (∀ g, g < e → chosen g r) → (T e).member r

variable {T : E → Fibre H K S}

omit [LinearOrder K] in
theorem Cursors.limit (f : Cursors H T) (h : letI := numOrder H; KeyDecode.Numbers A)
    (c : Carrier T) (t : E) (ne : Nonempty (Set.Iio t))
    (many : ∀ g, g < t → ∃ u, g < u ∧ u < t) (d : E → Num V → Old V)
    (sel : ∀ g, g < t → ∀ j, c.chosen g (d g j)) :
    Nonempty (Limit (fun g : Set.Iio t => T g.val) (T t) (fun g => d g.val)) := by
  letI := numOrder H
  letI := numBot (H := H) h
  refine ⟨fun g => c.chosen g.val,?_,fun r all => c.full _ ne r (fun g l => all ⟨g,l⟩),?_⟩
  · intro g u le i
    rcases le.eq_or_lt with rfl|l
    · exact sel _ g.property i
    exact c.earlier _ _ (c.subset _ _ (sel _ u.property i)) _ l
  intro r mr
  have finite : f.cut t r = ⊥ ∨ ∃ i, ∀ j, j < f.cut t r ↔ j ≤ i := by
    rcases h.pred (f.cut t r) with e|⟨i,q⟩
    · exact .inl e
    exact .inr ⟨i,fun j => by rw [← q,h.lt_succ]⟩
  obtain ⟨g,stable⟩ := final_cut (cut := fun u : Set.Iio t => f.cut u.val r) finite
    (fun _ u le => f.mono _ _ _ le (c.subset _ _ (c.earlier t r mr _ u.property)))
    (fun u => f.mono _ _ _ u.property.le mr) (by
      intro i l
      obtain ⟨u,ut,lt⟩ := f.hit _ ne many r mr _ l
      exact ⟨⟨u,ut⟩,lt⟩)
  exact ⟨g,fun u le => f.read _ _ u.property.le r mr (stable u le)⟩

#print axioms nameMin
#print axioms Shift.moved
#print axioms Cursors.limit
end R5WDescent
