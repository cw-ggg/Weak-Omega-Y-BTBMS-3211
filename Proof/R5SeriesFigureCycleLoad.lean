import R5SeriesFigureCycleParse

/-! 读回后每个构造分支必能命中。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle.Side
open Fall (project four inject marked Read)
open Reader (pick chosen missed)
variable {K j r n i : ℕ} {p q s t : Data} {δ : Bool}
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

theorem power_ok (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (δ : Bool) : v.step K δ f (v.key (inject δ j p q)) ≠ none := by
  intro e;have b := (missed.mp e).2
  cases δ
  · obtain ⟨i,m,w⟩ := v.final_eq a d.short.1 l
    simp [inject,power,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b
  obtain ⟨i,m,w,_⟩ := v.pack_eq a d.short.1 l
  simp [inject,power,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b

theorem port_next (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (b : Read j p (pack j r p q) t) (e : v.step K δ f (v.key t) = none) :
    v.finish δ f (v.key t) j r (pack j r p q) = none := by
  have u := (missed.mp e).1
  obtain ⟨i,m,w,_⟩ := v.place a g d l b
  have k := (verified _ _).mpr ⟨_,_,a,g⟩
  simpa [port,i,m,w,h,l,k,a.good.tier.1,a.public.1] using u

theorem high_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (w : ¬ Tight j r (pack j r p q)) (δ : Bool) : v.step K δ f (v.key (crest (pack j r p q))) ≠ none := by
  intro e
  have u := port_next a g d l h (crest_known (marked a g d.short l) w) e
  simp [finish,w] at u

theorem row_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (n i : ℕ) (δ : Bool) : v.step K δ f (v.key (point (pack j r p q) n i)) ≠ none := by
  intro e
  have k := point_position (marked a g d.short l) n i
  have u := port_next a g d l h k.toRead e
  unfold finish at u;split at u
  · contradiction
  simp [v.stage k,v.number k] at u

theorem lower_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (b : Shape K true t) (u : t.2 < (four (point (pack j r p q) n i)).2) (h : f (v.key q) = some q)
    (y : f (v.key t) = some t) (δ : Bool) : v.step K δ f (v.key (project δ (point (pack j r p q) n i) t)) ≠ none := by
  intro e
  have m := marked a g d.short l
  have z := locate δ m b.short.1 u
  have k := port_next a g d l h z.toRead e
  unfold finish at k;split at k
  · contradiction
  simp only [v.stage z,v.number z] at k
  split at k
  · contradiction
  simp [(v.smaller (δ:=δ) m b.short.1 u).1,v.recovered m b.short.1 u,y,u] at k

theorem missed_next (e : v.parse K (n+1) y = none) : v.toSide.inner K y = none ∧
    v.toSide.combine (v.parse K n) y = none ∧ v.step K true (v.parse K n) y = none := by
  change v.next K (v.parse K n) y = none at e
  simpa only [next,missed] using e

theorem known (d : Shape K true p) (h : v.parse K n (v.key p) ≠ none) : v.parse K n (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨a,b⟩ := v.sound _ _ e;rw [e,v.agree a.short.1 d.short.1 b]

end R5Series.Figure.Gate.Cycle.Side
