import R5ZHZYCoreForm
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second R5ZHZYTrace
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n r l m : ℕ}
  {s : X → Vec V n} {T : X → Tables V 1 r} {S : X → Tables V 1 l}

theorem Rep.eval (f : Form 1 l m) {v : X → Vec V m} (p : ∀ i, Var s (fun u => v u i))
    (d : ∀ {Y : Type} {k : ℕ} (π : Y → X) {w : Y → Vec V k} (j : Fin l) {a b : Y → Old V},
      Var w a → Var w b → Rep w (T ∘ π) (fun u => S (π u) j (fun _ => a u) (b u))) :
    Rep s T (fun u => f.holds (All V) (S u) (v u)) := by
  induction f generalizing X n with
  | eq i j => exact eq (p i) (p j)
  | mem i j => exact mem (p i) (p j)
  | row i a j =>
    have h : a = fun _ => a 0 := funext fun t => congrArg a (Subsingleton.elim t _)
    rw [h]
    exact d id i (p _) (p _)
  | neg _ ih => exact (ih p d).neg
  | and _ _ ih jh => exact (ih p d).and (jh p d)
  | ex f ih =>
    change Rep s T (fun u => ∃ y, True ∧ f.holds (All V) (S u) (Fin.cons y (v u)))
    simp only [true_and]
    refine ex (ih (v:=push v) (S:=S ∘ Prod.fst) ?_ ?_)
    · intro i
      cases i using Fin.cases with
      | zero => simp only [push,Fin.cons_zero]; exact Var.here _
      | succ i => simp only [push,Fin.cons_succ]; exact (p i).up
    exact fun π => d (Prod.fst ∘ π)

theorem Rep.plug (f : Form 1 r m) {v : X → Vec V m} (p : ∀ i, Var s (fun u => v u i)) :
    Rep s T (fun u => f.holds (All V) (T u) (v u)) :=
  eval f p (by intro Y k π w j a b x y; exact row j x y)

/-- 把带有限块号的关系表读作旧部中的一张二元表。 -/
def pack (H : HeadData V) (A : Tables V 1 r) : Tables V 1 1 :=
  fun _ w x => ∃ j q, key H j.val q = w 0 ∧ A j (fun _ => q) x

abbrev args (k x z : Old V) := input (fun _ : Fin 1 => k) x z

theorem translate (H : HeadData V) (f : Form 1 1 3) (i : Fin r) :
    ∃ g : Form 1 (i.val+1) 3, ∀ (A : Tables V 1 (i.val+1)) (q x z : Old V),
      g.holds (All V) A (args q x z) ↔ f.holds (All V) (pack H A) (args (key H i.val q) x z) := by
  let Y := Tables V 1 (i.val+1) × Vec V 3
  let v : Y → Vec V 3 := Prod.snd
  let A : Y → Tables V 1 (i.val+1) := Prod.fst
  have u (j : Fin 3) : Var v (fun y => v y j) := ⟨j,fun _ => rfl⟩
  let p := fun (y : Y) (t : Old V) => f.holds (All V) (pack H (A y)) (args t (v y 1) (v y 2))
  have h : Rep v A (fun y => ∃ t, key H i.val (v y 0) = t ∧ p y t) := by
    refine Rep.ex ((Rep.keyEq H i.val (u 0).up (.here _)).and ?_)
    refine Rep.eval (X:=Y × Old V) (S:=fun y => pack H (A y.1)) (v:=fun y => args y.2 (v y.1 1) (v y.1 2)) f ?_ ?_
    · intro j
      fin_cases j
      · exact Var.here _
      · exact (u 1).up
      exact (u 2).up
    intro B k π w j a b t l
    refine Rep.any t ?_
    intro j
    exact Rep.ex ((Rep.keyEq H j.val (.here _) t.up).and (Rep.row j (.here _) l.up))
  obtain ⟨g,e⟩ := h
  refine ⟨g,fun R q x z => (e (R,args q x z)).trans ?_⟩
  simp only [exists_eq_left']
  rfl

def rules (H : HeadData V) (f : Form 1 1 3) (r : ℕ) : Rules r := fun i => (translate H f i).choose

abbrev address (i : Fin r) (q : O H) := key H i.val (obj H q)

theorem packed (B : Tab H r) (i j : Fin r) (q v : O H) (x : Old V) :
    pack H (mask (spread B) i (vec q)) 0 (fun _ => address j v) x ↔
      atTime j v < atTime i q ∧ B j v x := by
  constructor
  · rintro ⟨a,y,e,k,h⟩
    obtain ⟨l,rfl⟩ := key_inj e
    obtain rfl : idx i a = j := Fin.ext l
    refine ⟨Prod.Lex.lt_iff.mpr ?_,(spread_at B _ _ _).mp h⟩
    rcases (show idx i a ≤ i from Nat.le_of_lt_succ a.isLt).lt_or_eq with t|t
    · exact .inl t
    exact .inr ⟨t,(prev_one _ _).mp (k t)⟩
  rintro ⟨l,h⟩
  have t : j < i ∨ j = i ∧ v < q := Prod.Lex.lt_iff.mp l
  have m : j ≤ i := t.elim LT.lt.le (fun p => p.1.le)
  refine ⟨⟨j.val,Nat.lt_succ_of_le m⟩,obj H v,rfl,fun e => ?_,(spread_at B j v x).mpr h⟩
  exact (prev_one _ _).mpr ((t.resolve_left (not_lt.mpr (show j = i from e).ge)).2)

theorem cell {B : Tab H r} {z : Old V} {f : Form 1 1 3} (h : Solves (rules H f r) z B)
    (i : Fin r) (q : O H) (x : Old V) : B i q x ↔
    f.holds (All V) (pack H (mask (spread B) i (vec q))) (args (address i q) x z) :=
  (h i q x).trans ((translate H f i).choose_spec _ _ _ _)
end
end R5ZHZYCore
