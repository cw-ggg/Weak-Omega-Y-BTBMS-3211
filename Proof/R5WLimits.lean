import R5WLimitsAxis

/-! The cofinal samples are read from the actual earlier merge cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChart
variable {U E K S X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {g : U}

def Probe (P : Setup C H n K S) (g : U) {t : E} (p : Num V → Set.Iio t)
    (a : Label H) (x y : Old V) :=
  ∃ i, OldInduction.old H i = x ∧ view V g (P.tick (p i).val (R5WClock.merge H)) y ∧
    (P.raw (p i).val).name y = a

theorem probe_def (P : Setup C H n K S) (g : U) {t : E} (m : Stamped C)
    (p : Num V → Set.Iio t) (read : Eval V {nat} (fun e : Set.Iio t => C.code e.val) p)
    (a : Label H) : Def V (up {old} old) (fun z => Probe P g p a z.1 z.2) := by
  obtain ⟨B,eq⟩ := m.before H t
  have r : Eval V {nat} B.code p := by rw [eq]; exact read
  let Γ := up (up {old (V := V)} (old (V := V))) (nat (V := V))
  have i : Eval V Γ B.code (fun z => p z.2) := by
    apply r.comp Prod.snd
    rintro _ rfl
    exact Term.snd _ _
  have x : Term {old} (old (V := V)) := .inl rfl
  unfold Probe
  refine Def.ex (S := fun z : (Old V × Old V) × Num V => OldInduction.old H z.2 = z.1.1 ∧
    view V g (P.tick (p z.2).val (R5WClock.merge H)) z.1.2 ∧ (P.raw (p z.2).val).name z.1.2 = a) ?_ (numbers H)
  have n : Term Γ (nat ∘ Prod.snd) := Term.snd _ _
  refine (eq_old_def (Γ := Γ) (x := fun z => OldInduction.old H z.2) (y := fun z => z.1.1)
    n ((x.fst _).fst _)).and ?_
  refine i.bind B.cover (S := fun z => view V g (P.tick z.2.val (R5WClock.merge H)) z.1.1.2 ∧
    (P.raw z.2.val).name z.1.1.2 = a) ?_
  have e : Term (up Γ B.code) (fun z => C.code z.2.val) := by rw [eq]; exact Term.snd _ _
  have y : Term (up Γ B.code) (fun z => old z.1.1.2) := ((Term.snd _ _).fst _).fst _
  let f := fun z : ((Old V × Old V) × Num V) × Set.Iio t => z.2.val
  let v := fun z : ((Old V × Old V) × Num V) × Set.Iio t => z.1.1.2
  have q := (P.test (W := fun _ => view V g) (known_view (Term.const g)) (e := f) e).name (x := v) y
  have l : Eval V (up Γ B.code) mark (fun _ => tag a) := Eval.of_term mark_inj (Term.const _)
  exact (P.chart.read P.grid (W := fun _ => view V g) (known_view (Term.const g)) (e := f)
    (s := fun _ => R5WClock.merge H) (x := v) e (Eval.constAxis _) y).and
      ((l.bind (bounded H) q).congr fun _ => (strict_tag H).injective.eq_iff)

variable {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F}

/-- No sample is input. One monotone sample works for every name at this
limit. Only the local square test on those earlier bits remains. -/
theorem probe (run : P.run g) (ne : Nonempty (Set.Iio t))
    (many : ∀ u, u < t → ∃ v, u < v ∧ v < t) (narrow : ¬ Wide M.toHeadData (events F D) t) :
    ∃ p : Num V → Set.Iio t, (letI := numOrder M.toHeadData; Monotone p) ∧
      Eval V {nat} (fun e : Set.Iio t => (events F D).code e.val) p ∧ Cofinal M.toHeadData p ∧
      ∀ a, Def V (up {old} old) (fun z => Probe P g p a z.1 z.2) ∧
        (OnSquares M (Probe P g p a) → LocalBits M P g t a) := by
  obtain ⟨p,mono,r,c⟩ := (cofinality D P.names P.h ne many).resolve_left narrow
  refine ⟨p,mono,r,c,fun a => ⟨probe_def P g (stamped F D) p r a,fun test => .inr ⟨p,c,?_⟩⟩⟩
  have eq : Probe P g p a = fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
      P.picked (view V g) (p i).val y ∧ (P.raw (p i).val).name y = a := by
    funext x y
    simp only [Probe,P.merge_eq run]
  rw [eq] at test
  exact test
end R5WLimits
