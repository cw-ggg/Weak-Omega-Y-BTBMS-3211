import R5WWindowsRows

set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}
  {p : Num V → Set.Iio t} {Q : Num V → Old V → Prop}

/-- 只在中切以后询问采样，允许旧输入和完整行检验混用。 -/
def Paid (P : Setup (events F D) M.toHeadData n K S) (g : U) :=
  ∀ t, (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ i, i < t → ∃ l, i < l ∧ l < t) →
    ¬ Wide M.toHeadData (events F D) t →
    ∃ p : Num V → Set.Iio t, ReadableAt D p ∧ Cofinal M.toHeadData p ∧ Ready P g p

theorem old_paid (s : PaidInput P g) : Paid P g := by
  intro t l ne many small
  obtain ⟨p,r,c,d⟩ := s t l ne many small
  exact ⟨p,r,c,.inl d⟩

theorem same_right {Y : Type} {G : Source M.toHeadData n Y}
    {B : Setup (events G D) M.toHeadData n K S} {j : U}
    (c : Common B P) (r : B.run j) (s : P.run g) :
    Ready B j (rightCut G) ↔ Ready P g (rightCut F) := by
  letI := numOrder M.toHeadData
  have eq : Bit B j (rightCut G) = Bit P g (rightCut F) := by
    funext i
    exact (c.same r s (e := bareDue G i) (f := bareDue F i) (bare_before _ _).le (bare_value G F i)).2
  have m (T : Type) (Z : Source M.toHeadData n T) : Monotone (rightCut Z) :=
    fun _ _ l => (bare_strict Z).monotone l
  exact or_congr (common c r s) (and_congr (iff_of_true (m _ G) (m _ F))
    (iff_of_eq (congrArg (ThinRows M.toHeadData) eq)))

theorem limit (run : P.run g) (first : Ready P g (rightCut F)) (later : Paid P g)
    (t : Event F) (prev : ∀ i, i < t → SeenAt P g i) : LimitAt P g t := by
  intro ne many small
  rcases limit_cases P.h t ne many with rfl|l
  · exact resolve run ne (right_read D) (right_cofinal F) (fun i => prev _ (bare_before F i)) first
  obtain ⟨p,r,c,d⟩ := later t l ne many small
  exact resolve run ne r c (fun i => prev _ (p i).property) d

/-- 归纳式只有 SeenAt。改读表与原表共用同一个实际图。 -/
theorem using_limits {T : Setup (events F D) M.toHeadData n K S}
    (run' : T.run g) (same : P.picked (view V g) = T.picked (view V g))
    (agree : ∀ t y, (P.actual (view V g) t).member y ↔ (T.actual (view V g) t).member y)
    (frozen : T.Frozen (view V g)) (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (inputs : ∀ t, Inputs M T t)
    (lim : ∀ u, (∀ i, i < u → SeenAt P g i) → LimitAt P g u) :
    Windows P g ∧ ∀ t, SeenAt P g t := by
  have seen : ∀ t, SeenAt P g t := by
    apply (stamped F D).induction M.toHeadData (seen_def P g)
    intro t ih
    unfold SeenAt
    rw [same]
    refine R5WArrivals.through run' (stamped F D) frozen stock t (fun i _ => inputs i) ?_
    intro i le ne many small b
    obtain ⟨s,h⟩ := lim i (fun u l => ih _ (l.trans_le le)) ne many small b
    exact ⟨s,fun y m => (h y m).trans (agree i y)⟩
  exact ⟨fun t _ => lim t (fun i _ => seen i),seen⟩

theorem all_windows {T : Setup (events F D) M.toHeadData n K S}
    (run : P.run g) (run' : T.run g) (same : P.picked (view V g) = T.picked (view V g))
    (agree : ∀ t y, (P.actual (view V g) t).member y ↔ (T.actual (view V g) t).member y)
    (frozen : T.Frozen (view V g)) (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (inputs : ∀ t, Inputs M T t) (first : Ready P g (rightCut F)) (later : Paid P g) :
    Windows P g ∧ ∀ t, SeenAt P g t :=
  using_limits run' same agree frozen stock inputs (limit run first later)
end R5WWindows
