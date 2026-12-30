import R5SeriesFigureCycleLoad

/-! 两个递归分量各自受同一个本侧长度约束。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle.Side
open Fall (project four inject marked)
open Reader (pick chosen missed)
variable {K j r n : ℕ} {p q s t : Data} {δ : Bool}
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

theorem complete (v : Side α) (a : Shape K δ p) (w : v.size (v.key p) ≤ n) (e : δ = true) :
    v.parse K n (v.key p) = some p := by
  induction a generalizing n with
  | good => contradiction
  | base d =>
    have u := (v.toSide.inner_iff K _ _).mpr ⟨d,rfl⟩
    cases n with
    | zero => exact u
    | succ n => exact known (.base d) (fun h => Option.some_ne_none _ (u.symm.trans (missed_next h).1))
  | @plus p q a b f ih jh =>
    obtain ⟨m,h,k⟩ := v.split a.short b.short f
    cases n with
    | zero => omega
    | succ n =>
      apply known (.plus a b f)
      intro y
      have r := (missed_next y).2.1
      have i := ih (by omega : v.size (v.key p) ≤ n) rfl
      have j := jh (by omega : v.size (v.key q) ≤ n) rfl
      simp [Zero.Side.combine,m,i,j,h,k,f] at r
  | @power δ j p q b d l ih =>
    subst δ
    have s := (v.pack_eq b d.short.1 l).2.2.2
    change v.size (v.key (pack j 0 p q)) ≤ n at w
    have y := b.wide
    cases n with
    | zero => omega
    | succ n =>
      apply known (.power b d l)
      exact fun h => power_ok b d l (ih (by omega : v.size (v.key q) ≤ n) rfl) true (missed_next h).2.2
  | @high δ j r p q b g d l w0 ih =>
    subst δ
    have r0 := (v.read b g d.short.1 l).2.2.2
    have k := v.size_crest (pack j r p q)
    cases n with
    | zero => omega
    | succ n =>
      apply known (.high b g d l w0)
      exact fun h => high_ok b g d l (ih (by omega : v.size (v.key q) ≤ n) rfl) w0 true (missed_next h).2.2
  | @row δ j r p q b g d l m i ih =>
    subst δ
    have r0 := (v.read b g d.short.1 l).2.2.2
    have k := v.size_row (pack j r p q) m i
    have z := b.wide
    cases n with
    | zero => omega
    | succ n =>
      apply known (.row b g d l m i)
      exact fun h => row_ok b g d l (ih (by omega : v.size (v.key q) ≤ n) rfl) m i true (missed_next h).2.2
  | @lower δ j r m i p q t b g d l a u ih jh =>
    subst δ
    have r0 := (v.read b g d.short.1 l).2.2.2
    have o := v.size_row (pack j r p q) m i
    obtain ⟨k,f⟩ := v.smaller (δ:=true) (marked b g d.short l) a.short.1 u
    have m := f rfl
    cases n with
    | zero => omega
    | succ n =>
      apply known (.lower b g d l a u)
      intro e
      exact lower_ok b g d l a u (ih (by omega : v.size (v.key q) ≤ n) rfl)
        (jh (by omega : v.size (v.key t) ≤ n) rfl) true (missed_next e).2.2

theorem inner_iff (v : Side α) (K : ℕ) (y : α) (p : Data) :
    v.inner K y = some p ↔ Shape K true p ∧ v.key p = y := by
  refine ⟨v.inner_sound K,?_⟩
  rintro ⟨a,rfl⟩;exact v.complete a le_rfl rfl

theorem inner_ok (v : Side α) (b : Shape K true p) : v.inner K (v.key p) = some p :=
  (v.inner_iff _ _ _).mpr ⟨b,rfl⟩

theorem top_known (a : Shape K false p) (b : v.run (v.key p) ≠ none) : v.run (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp b
  obtain ⟨⟨_,c⟩,h⟩ := run_sound e;rw [e,v.ranked c.outer.rank a.outer.rank h]

theorem top_complete (v : Side α) (a : Shape K false p) : v.run (v.key p) = some p := by
  apply top_known a
  intro h
  simp only [run,v.tier_eq a.outer,missed] at h
  cases a with
  | good g =>
    have e := (v.base_eq _ _).mpr ⟨⟨_,g⟩,rfl⟩
    exact Option.some_ne_none _ (e.symm.trans h.1)
  | row b g d l m i => exact row_ok b g d l (v.inner_ok d) m i false h.2
  | power b d l => exact power_ok b d l (v.inner_ok d) false h.2
  | high b g d l w => exact high_ok b g d l (v.inner_ok d) w false h.2
  | lower b g d l a u => exact lower_ok b g d l a u (v.inner_ok d) (v.inner_ok a) false h.2

theorem graph (v : Side α) (y : α) (p : Data) : v.run y = some p ↔ (∃ K, Shape K false p) ∧ v.key p = y := by
  refine ⟨run_sound,?_⟩
  rintro ⟨⟨_,a⟩,rfl⟩;exact v.top_complete a

end R5Series.Figure.Gate.Cycle.Side
