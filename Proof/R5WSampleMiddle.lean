import R5WSampleBits
import R5WFreezeBare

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

noncomputable def rightCut (F : Source H n X) (i : Num V) : Set.Iio (middle F) :=
  ⟨bareDue F i,bare_before F i⟩

theorem right_read (D : Five M.toHeadData (n+2)) : ReadableAt D (rightCut F) :=
  bare_read F D (i := Prod.fst) (e := fun z : Num V × Set.Iio (middle F) => z.2.val)
    ((show Term {nat} (nat (V := V)) from .inl rfl).fst _) (Term.snd _ _)
    |>.congr fun z => Subtype.val_injective.eq_iff (a := rightCut F z.1) (b := z.2)

theorem right_cofinal (F : Source H n X) : Cofinal H (rightCut F) := by
  letI := numOrder H
  intro u l
  obtain ⟨k,h⟩ := bare_cofinal F u l
  refine ⟨k,fun i le => ?_⟩
  have a : i < bump H i := (cast_strict H).lt_iff_lt.mp (bump_gt H i)
  have b := h (bump H i) (le.trans a.le)
  simpa only [rightCut,bareSample,bareDue,apply_dite Subtype.val] using b

/-- A condition on just the right cuts of the bare run. -/
def BareSteps (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  Steps M.toHeadData P.A (Bit P g (rightCut F))

theorem middle_members (run : P.run g) (s : BareSteps P g) :
    ∀ b, Window b (P.actual (view V g) (middle F)).member :=
  members run ⟨rightCut F P.A.zero⟩ (right_read D) (right_cofinal F) s

variable {Y : Type} {G : Source M.toHeadData n Y}
  {B : Setup (events G D) M.toHeadData n K S} {j : U}

/-- The preliminary table and the paid table have identical sampled bits,
including those at nonstandard heights. -/
theorem same_steps (c : Common B P) (r : B.run j) (s : P.run g) :
    BareSteps B j ↔ BareSteps P g := by
  have eq : Bit B j (rightCut G) = Bit P g (rightCut F) := by
    funext i
    exact (c.same r s (e := bareDue G i) (f := bareDue F i) (bare_before _ _).le (bare_value G F i)).2
  unfold BareSteps
  rw [c.ar,eq]

/-- It suffices to read the final name correctly on actual survivors. -/
theorem by_name (H : HeadData V) (b : Old V) {Q R : Old V → Prop}
    (w : Window b Q) {L : Old V → Prop} (d : Bare.Endpoint.Local.Def H {old} L)
    (agree : ∀ y, Mem (part V) y b → Q y → (L y ↔ R y)) :
    Window b (fun y => Q y ∧ R y) := by
  obtain ⟨s,h⟩ := w
  have a : Bare.Endpoint.Local.Def H {old} (fun y => Mem (part V) y s) :=
    Bare.Endpoint.Local.Def.mem (.inl rfl) (.const _ (.old s.property))
  obtain ⟨u,p⟩ := R5WFreeze.Safe.slice (a.and d) b
  exact ⟨u,fun y m => (p y m).trans ((and_congr_left' (h y m)).trans (and_congr_right (agree y m)))⟩

/-- Only the non-isolated paid left cuts and the last cut can still need
an input in the complete run. -/
def Later (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  ∀ t, (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
    ¬ Wide M.toHeadData (events F D) t →
    ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧ Steps M.toHeadData P.A (Bit P g p)

theorem vacant_later {B : Setup (events (vacant M.toHeadData n) D) M.toHeadData n K S}
    (j : U) : Later B j := by
  let Z := vacant M.toHeadData n
  rintro t (⟨x,_⟩|rfl) _ many _
  · exact x.elim
  obtain ⟨u,a,b⟩ := many (middle Z) (by_row Z (by simp [row,middle,R5WChart.last,R5WChart.single,site]))
  rcases cases_event Z u with rfl|⟨i,h,c,rfl⟩|rfl|⟨x,_,_⟩|rfl
  · exact (a.not_ge (bottom _ _)).elim
  · exact (a.not_ge (by_row Z (by simp [row,middle,R5WChart.empty,R5WChart.single,site])).le).elim
  · exact a.false.elim
  · exact x.elim
  exact b.false.elim

def Windows (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  ∀ t, t = middle F ∨ (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
    ¬ Wide M.toHeadData (events F D) t → ∀ b, Window b (P.actual (view V g) t).member

theorem all_members (run : P.run g) (s : BareSteps P g) (u : Later P g) : Windows P g := by
  rintro t (rfl|l) ne many small
  · exact middle_members run s
  obtain ⟨p,r,c,f⟩ := u t l ne many small
  exact members run ne r c f

/-- The same hypotheses and conclusion as the `limit` field. -/
def LimitCheck (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  ∀ t, t = middle F ∨ (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
    ¬ Wide M.toHeadData (events F D) t → ∀ a, Falling (P.actual (view V g) t) a →
      LocalBits M P g t a

theorem checks (q : R5WLimits.Physical M P) (bare : ∀ i h,
    PairAt P g (R5WChart.empty F i h false) (R5WChart.empty F i h true))
    (word : ∀ x, PairAt P g (paid F x false) (paid F x true)) (lim : LimitCheck P g) :
    Checks M P g := ⟨q,bare,word,lim⟩
end R5WSample
