import R5SeriesFigureArchLoad

/-! 真模式和整秩模式的语法完备性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
namespace Side
open Fall (inject)
open Reader (pick chosen missed)
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

omit [DecidableEq α] in
theorem limits (v : Side α) (u : Seat K j r p q ls z)
    (w : Located K (pack j r p q) (boundAt j r p q) ls z n t) :
    v.size (v.key q) < v.size (v.key t) ∧ ∀ c ∈ ls, v.size (v.key c) < v.size (v.key t) := by
  have g := (v.read u.roof u.pos u.cap.1 u.low).2.2.2
  have h := v.budget w;have k := u.roof.wide
  exact ⟨by omega,v.lower w⟩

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
    have k := v.size_peak (pack j r p q)
    cases n with
    | zero => omega
    | succ n =>
      apply known (.high b g d l w0)
      exact fun h => high_ok b g d l (ih (by omega : v.size (v.key q) ≤ n) rfl) w0 true (missed_next h).2.2
  | @point δ j r p q z ls u d f m ih jh =>
    subst δ
    obtain ⟨l,h⟩ := v.limits u (u.at_row m)
    cases n with
    | zero => omega
    | succ n =>
      apply known (.point u d f m)
      intro e
      refine point_ok u d (ih (by omega : v.size (v.key q) ≤ n) rfl) ?_ m true (missed_next e).2.2
      intro c k;exact jh c k (by have := h c k;omega) rfl
  | @lower δ j r m p q z c ls u d f b y ih jh kh =>
    subst δ
    obtain ⟨l,h⟩ := v.limits u (u.at_project true b.short.1 y)
    have k := v.smaller (δ:=true) u b.short.1 y rfl
    cases n with
    | zero => omega
    | succ n =>
      apply known (.lower u d f b y)
      intro e
      refine lower_ok u d b y (ih (by omega : v.size (v.key q) ≤ n) rfl) ?_
        (kh (by omega : v.size (v.key c) ≤ n) rfl) true (missed_next e).2.2
      intro a h0;exact jh a h0 (by have := h a h0;omega) rfl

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
  | point u d f n => exact point_ok u d (v.inner_ok d) (fun c i => v.inner_ok (f c i)) n false h.2
  | power b d l => exact power_ok b d l (v.inner_ok d) false h.2
  | high b g d l w => exact high_ok b g d l (v.inner_ok d) w false h.2
  | lower w d f a u => exact lower_ok w d a u (v.inner_ok d) (fun c i => v.inner_ok (f c i)) (v.inner_ok a) false h.2

theorem graph (v : Side α) (y : α) (p : Data) : v.run y = some p ↔ (∃ K, Shape K false p) ∧ v.key p = y := by
  refine ⟨run_sound,?_⟩
  rintro ⟨⟨_,a⟩,rfl⟩;exact v.top_complete a

end Side
end R5Series.Figure.Gate.Arch
