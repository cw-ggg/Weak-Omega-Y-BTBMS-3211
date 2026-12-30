import R5SeriesFigureFallParse

/-! 读回后每个构造分支必能命中。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Fall.Side
open Reader (pick chosen missed)
variable {K j r n : ℕ} {p q s t : Data} {δ : Bool}
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

theorem power_ok (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (δ : Bool) : v.step K δ f (v.key (inject δ j p q)) ≠ none := by
  intro e;have b := (missed.mp e).2
  cases δ
  · obtain ⟨i,m,w⟩ := v.final_eq a d.short.1 l
    simp [inject,power,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b
  obtain ⟨i,m,w,_⟩ := v.pack_eq a d.short.1 l
  simp [inject,power,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b

theorem port_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (δ : Bool) : v.step K δ f (v.key (pack j r p q)) ≠ none := by
  intro e;have b := (missed.mp e).1
  obtain ⟨i,m,w,_⟩ := v.read a g d.short.1 l
  have k := (verified _ _).mpr ⟨_,_,a,g⟩
  simp [port,finish,i,m,w,h,l,k,a.good.tier.1,a.public.1] at b

theorem port_next (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (b : Read j p (pack j r p q) t) (e : v.step K δ f (v.key t) = none) :
    v.finish δ f (v.key t) (pack j r p q) = none := by
  have u := (missed.mp e).1
  obtain ⟨i,m,w,_⟩ := v.load a g d l b
  have k := (verified _ _).mpr ⟨_,_,a,g⟩
  simpa [port,i,m,w,h,l,k,a.good.tier.1,a.public.1] using u

theorem four_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (δ : Bool) : v.step K δ f (v.key (four (pack j r p q))) ≠ none := by
  intro e
  have u := port_next a g d l h (read_four (marked a g d.short l)) e
  unfold finish at u;split at u
  · contradiction
  simp at u

theorem lower_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (b : Shape K true t) (u : t.2 < (four (pack j r p q)).2) (h : f (v.key q) = some q)
    (y : f (v.key t) = some t) (δ : Bool) : v.step K δ f (v.key (project δ (pack j r p q) t)) ≠ none := by
  intro e
  have m := marked a g d.short l
  have k := port_next a g d l h (read_project δ m b.short.1 u) e
  unfold finish at k;split at k
  · contradiction
  split at k
  · contradiction
  simp [(v.shrink (δ:=δ) m b.short.1 u).1,v.read_back m b.short.1 u,y,u] at k

theorem missed_next (e : v.parse K (n+1) y = none) : v.toSide.inner K y = none ∧
    v.toSide.combine (v.parse K n) y = none ∧ v.step K true (v.parse K n) y = none := by
  change v.next K (v.parse K n) y = none at e
  simpa only [next,missed] using e

theorem known (d : Shape K true p) (h : v.parse K n (v.key p) ≠ none) : v.parse K n (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨a,b⟩ := v.sound _ _ e;rw [e,v.agree a.short.1 d.short.1 b]

end R5Series.Figure.Gate.Fall.Side
