import R5SeriesFigureZeroParse

/-! 非唯一的语法分支只会返回同一个实际配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Zero.Side
open Reader (pick chosen missed)
variable {α : Type} [DecidableEq α] {K j r n : ℕ} {p q : Data} {s : α} {f : α → Option Data} {v : Side α}

theorem known (d : Form K p) (h : v.parse K n (v.key p) ≠ none) : v.parse K n (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨a,b⟩ := v.sound _ _ e;rw [e,v.equal a d b]

theorem port_eq (v : Side α) (a : Roof K j r p) (g : 0 < r) (d : Form K q) (l : q.2 < p.2)
    (w : f (v.key q) = some q) : v.toReader.enter K f (v.key (pack j r p q)) = some (pack j r p q) := by
  obtain ⟨i,b,e,_⟩ := v.read a g d.short.1 l
  have h := (verified _ _).mpr ⟨_,_,a,g⟩
  simp [Reader.enter,i,b,e,w,h,a.good.tier.1,a.public.1,l]

theorem missed_next (e : v.parse K (n+1) s = none) :
    v.combine (v.parse K n) s = none ∧ v.basic K s = none ∧
      v.toReader.enter K (v.parse K n) s = none ∧ v.power K (v.parse K n) s = none := by
  change v.next K (v.parse K n) s = none at e
  simpa only [next,missed] using e

theorem complete (v : Side α) (a : Form K p) (w : v.size (v.key p) ≤ n) :
    v.parse K n (v.key p) = some p := by
  induction a generalizing n with
  | base a c =>
    have e := (v.basic_iff K _ _).mpr ⟨⟨a,rfl⟩,c⟩
    cases n with
    | zero => exact e
    | succ n => exact known (.base a c) (fun h => Option.some_ne_none _ (e.symm.trans (missed_next h).2.1))
  | @port j r p q b g d l ih =>
    have r := (v.read b g d.short.1 l).2.2.2
    have y := b.wide
    cases n with
    | zero => omega
    | succ n =>
      apply known (.port b g d l)
      intro h
      have e := v.port_eq b g d l (ih (by omega : v.size (v.key q) ≤ n))
      exact Option.some_ne_none _ (e.symm.trans (missed_next h).2.2.1)
  | @power j p q b d l ih =>
    obtain ⟨i,t,u,k⟩ := v.pack_eq b d.short.1 l
    have y := b.wide
    cases n with
    | zero => omega
    | succ n =>
      apply known (.power b d l)
      intro h
      have m := (missed_next h).2.2.2
      have e := ih (by omega : v.size (v.key q) ≤ n)
      simp [power,i,t,u,e,l,(check_iff _ _ _).mpr b] at m
  | @plus p q a b f ih jh =>
    obtain ⟨e,h,k⟩ := v.split a.short b.short f
    cases n with
    | zero => omega
    | succ n =>
      apply known (.plus a b f)
      intro y
      have m := (missed_next y).1
      have i := ih (by omega : v.size (v.key p) ≤ n)
      have j := jh (by omega : v.size (v.key q) ≤ n)
      simp [combine,e,i,j,h,k,f] at m

theorem inner_iff (v : Side α) (K : ℕ) (s : α) (p : Data) :
    v.inner K s = some p ↔ Form K p ∧ v.key p = s := by
  refine ⟨v.inner_sound K,?_⟩
  rintro ⟨a,rfl⟩;exact v.complete a le_rfl

theorem top_known (a : Top K p) (b : v.run (v.key p) ≠ none) : v.run (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp b
  obtain ⟨⟨_,c⟩,h⟩ := run_sound e;rw [e,v.ranked c.rank a.rank h]

theorem top_complete (v : Side α) (a : Top K p) : v.run (v.key p) = some p := by
  apply top_known a
  intro h
  simp only [run,v.outer a,missed] at h
  cases a with
  | good g =>
    have e := (v.base_eq _ _).mpr ⟨⟨_,g⟩,rfl⟩
    exact Option.some_ne_none _ (e.symm.trans h.1)
  | @port j r p q b g d l =>
    have e := v.port_eq b g d l ((v.inner_iff K _ _).mpr ⟨d,rfl⟩)
    exact Option.some_ne_none _ (e.symm.trans h.2.1)
  | @power j p q b d l =>
    have m := h.2.2
    obtain ⟨i,w,t⟩ := v.final_eq b d.short.1 l
    have eq := (v.inner_iff K _ _).mpr ⟨d,rfl⟩
    simp [out,i,w,t,l,eq,(check_iff _ _ _).mpr b] at m

theorem graph (v : Side α) (s : α) (p : Data) : v.run s = some p ↔ (∃ K, Top K p) ∧ v.key p = s := by
  refine ⟨run_sound,?_⟩
  rintro ⟨⟨_,a⟩,rfl⟩;exact v.top_complete a

end R5Series.Figure.Gate.Zero.Side
