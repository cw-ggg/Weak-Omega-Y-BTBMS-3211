import R5WSampleGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open R5WChart
variable {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

def Bit (P : Setup (events F D) M.toHeadData n K S) (g : U)
    (p : Num V → Set.Iio t) (i : Num V) (y : Old V) :=
  P.picked (view V g) (p i).val y

def Named (P : Setup (events F D) M.toHeadData n K S) (g : U)
    (p : Num V → Set.Iio t) (a : Label M.toHeadData) (i : Num V) (y : Old V) :=
  Bit P g p i y ∧ (P.raw (p i).val).name y = a

abbrev ReadableAt (D : Five M.toHeadData (n+2)) (p : Num V → Set.Iio t) :=
  Eval V {nat} (fun e : Set.Iio t => (events F D).code e.val) p

theorem bit_def (P : Setup (events F D) M.toHeadData n K S) (g : U)
    {p : Num V → Set.Iio t} (read : ReadableAt D p) :
    Def V (up {nat} old) (fun z => Bit P g p z.1 z.2) := by
  let H := M.toHeadData
  obtain ⟨B,eq⟩ := (stamped F D).before H t
  have r : Eval V {nat} B.code p := by rw [eq];exact read
  refine (r.fst old).bind B.cover (S := fun z => P.picked (view V g) z.2.val z.1.2) ?_
  have a : Term (up (up {nat (V := V)} (old (V := V))) B.code) (fun z => (events F D).code z.2.val) := by
    rw [eq]; exact Term.snd _ _
  let f := fun z : (Num V × Old V) × Set.Iio t => z.2.val
  let y := fun z : (Num V × Old V) × Set.Iio t => z.1.2
  exact P.picked_def (W := fun _ => view V g) (known_view (Term.const g))
    (e := f) (x := y) a ((Term.snd _ _).fst _)

theorem named_def (run : P.run g) {p : Num V → Set.Iio t} (read : ReadableAt D p)
    (a : Label M.toHeadData) : Def V (up {nat} old) (fun z => Named P g p a z.1 z.2) := by
  let H := M.toHeadData
  have u := probe_def P g (stamped F D) p read a
  have l := u.comp (Δ := up {nat (V := V)} old) (fun z => (OldInduction.old H z.1,z.2)) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = old := hj
    exact (show Term {nat} (nat (V := V)) from .inl rfl).fst _)
  apply l.congr
  rintro ⟨i,y⟩
  simp only [H,comp_apply,Probe,P.merge_eq run,Named,Bit,(OldInduction.old_inj M.toHeadData).eq_iff,exists_eq_left]

theorem bit_limit (run : P.run g) (ne : Nonempty (Set.Iio t))
    {p : Num V → Set.Iio t} (cof : Cofinal M.toHeadData p) :
    letI := numOrder M.toHeadData
    ∀ y, ∃ k, ∀ i, k ≤ i → (Bit P g p i y ↔ (P.actual (view V g) t).member y) := by
  letI := numOrder M.toHeadData
  intro y
  by_cases yes : (P.actual (view V g) t).member y
  · exact ⟨P.A.zero,fun i _ => iff_of_true ((P.inter run t ne y).mp yes _ (p i).property) yes⟩
  have miss := mt (P.inter run t ne y).mpr yes
  push Not at miss
  obtain ⟨u,l,out⟩ := miss
  obtain ⟨k,h⟩ := cof _ l
  exact ⟨k,fun i h' => iff_of_false (fun m => out (prior_pick M P run (h i h') y m)) yes⟩

theorem members (run : P.run g) (ne : Nonempty (Set.Iio t))
    {p : Num V → Set.Iio t} (read : ReadableAt D p) (cof : Cofinal M.toHeadData p)
    (s : Steps M.toHeadData P.A (Bit P g p)) :
    ∀ b, Window b (P.actual (view V g) t).member :=
  window P.names P.h (bit_def P g read) s _ (bit_limit run ne cof)

theorem localBits (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    {p : Num V → Set.Iio t} (read : ReadableAt D p) (cof : Cofinal M.toHeadData p)
    (a : Label M.toHeadData) (s : Steps M.toHeadData P.A (Named P g p a)) :
    LocalBits M P g t a := by
  let H := M.toHeadData
  letI := numOrder H
  refine .inl (window P.names P.h (named_def run read a) s _ ?_)
  intro y
  obtain ⟨k,h⟩ := bit_limit run ne cof y
  by_cases m : (P.actual (view V g) t).member y
  · obtain ⟨u,v⟩ := settles run cuts t ne many y m
    obtain ⟨l,f⟩ := cof _ u.property
    refine ⟨max k l,fun i z => ?_⟩
    obtain ⟨i₁,i₂⟩ := max_le_iff.mp z
    have eq : (P.raw (p i).val).name y = (P.raw t).name y := (v (p i) (f i i₂)).1
    exact and_congr (h i i₁) (congrArg (· = a) eq).to_iff
  exact ⟨k,fun i z => iff_of_false (fun r => m ((h i z).mp r.1)) (fun r => m r.1)⟩

/-- One cofinal schedule works for all the labels and for the full carrier. -/
theorem narrow (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (small : ¬ Wide M.toHeadData (events F D) t) :
    ∃ p : Num V → Set.Iio t, (letI := numOrder M.toHeadData; Monotone p) ∧
      ReadableAt D p ∧ Cofinal M.toHeadData p ∧
      (Steps M.toHeadData P.A (Bit P g p) → ∀ b, Window b (P.actual (view V g) t).member) ∧
      ∀ a, Steps M.toHeadData P.A (Named P g p a) → LocalBits M P g t a := by
  obtain ⟨p,m,r,c,_⟩ := probe run ne many small
  exact ⟨p,m,r,c,members run ne r c,localBits run cuts ne many r c⟩
end R5WSample
