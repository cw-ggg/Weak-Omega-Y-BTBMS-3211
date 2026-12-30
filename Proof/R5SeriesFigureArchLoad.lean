import R5SeriesFigureArchParse

/-! 路径读回完备性。本侧长度同时控制全部闭段及其内部指标的递归。 -/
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

theorem path_ok (w : Located K s b ls z n t) (u : ls.length ≤ i)
    (h : ∀ c ∈ ls, f (v.key c) = some c)
    (k : ∀ b, Located K z b [] z n t → v.finish δ f (v.key t) z ≠ none) :
    v.path δ f (v.key t) i s b ≠ none := by
  induction ls generalizing s b i with
  | nil =>
    have e := (v.last_ok w).1
    obtain rfl := w.end_eq
    cases i with
    | zero => exact k _ w
    | succ n => simpa only [path,e,Bool.false_eq_true,if_false] using k _ w
  | cons q ls ih =>
    obtain ⟨e,a0⟩ := v.head_ok w
    have m := h _ List.mem_cons_self
    rw [List.length_cons] at u
    cases i with
    | zero => omega
    | succ i =>
      have z0 := ih w.next (Nat.le_of_succ_le_succ u) fun c l => h c (List.mem_cons_of_mem _ l)
      simpa only [path,e,if_true,a0,m,bind,Option.bind_some,w.limit] using z0

theorem read_path (w : Located K (pack j r p q) (boundAt j r p q) ls z n t)
    (h : ∀ c ∈ ls, f (v.key c) = some c)
    (k : ∀ b, Located K z b [] z n t → v.finish δ f (v.key t) z ≠ none) :
    v.load δ f (v.key t) j r p q ≠ none := by
  intro i0;simp only [load] at i0;split at i0
  · contradiction
  have l := v.budget w
  exact path_ok w (by omega : ls.length ≤ v.size (v.key t)) h k i0

theorem power_ok (a : Roof K j 0 p) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (δ : Bool) : v.step K δ f (v.key (inject δ j p q)) ≠ none := by
  intro e;have b := (missed.mp e).2
  cases δ
  · obtain ⟨i,m,w⟩ := v.final_eq a d.short.1 l
    simp [inject,power,Batch.zero_eq,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b
  obtain ⟨i,m,w,_⟩ := v.pack_eq a d.short.1 l
  simp [inject,power,Batch.zero_eq,i,m,w,h,l,(Zero.check_iff _ _ _).mpr a] at b

theorem port_next (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (b : Read j p (pack j r p q) t) (e : v.step K δ f (v.key t) = none) :
    v.load δ f (v.key t) j r p q = none := by
  have u := (missed.mp e).1
  obtain ⟨i,m,w,_⟩ := v.place a g d l b
  have k := (verified _ _).mpr ⟨_,_,a,g⟩
  simpa [port,Batch.positive_eq,i,m,w,h,l,k,a.good.tier.1,a.public.1] using u

theorem high_ok (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : f (v.key q) = some q) (w : ¬ Near j r p) (δ : Bool) : v.step K δ f (v.key (peak (pack j r p q))) ≠ none := by
  intro e
  have u := port_next a g d l h (high_read (marked a g d.short l) w) e
  simp [load,w] at u

theorem point_ok (w : Seat K j r p q ls z) (d : Shape K true q) (a : f (v.key q) = some q)
    (h : ∀ c ∈ ls, f (v.key c) = some c) (n : ℕ) (δ : Bool) : v.step K δ f (v.key (row z n)) ≠ none := by
  intro e
  have k := port_next w.roof w.pos d w.low a (w.read n) e
  refine read_path (w.at_row n) h ?_ k
  intro b u;simp [finish,(v.last_ok u).2]

theorem lower_ok (w : Seat K j r p q ls z) (d : Shape K true q) (u : Shape K true c) (l : c.2 < (four (row z n)).2)
    (a : f (v.key q) = some q) (h : ∀ c ∈ ls, f (v.key c) = some c) (y : f (v.key c) = some c) (δ : Bool) :
    v.step K δ f (v.key (project δ (row z n) c)) ≠ none := by
  intro e
  have k := port_next w.roof w.pos d w.low a (w.read_more δ u.short l) e
  refine read_path (w.at_project δ u.short.1 l) h ?_ k
  intro b i0
  simp only [finish,(v.last_ok i0).2];split
  · exact Option.some_ne_none _
  simp [v.recovered w u.short.1 l,y,l]

theorem missed_next (e : v.parse K (n+1) y = none) : v.toSide.inner K y = none ∧
    v.toSide.combine (v.parse K n) y = none ∧ v.step K true (v.parse K n) y = none := by
  change v.next K (v.parse K n) y = none at e
  simp only [next,missed] at e
  exact ⟨e.2.2,e.1,e.2.1⟩

theorem known (d : Shape K true p) (h : v.parse K n (v.key p) ≠ none) : v.parse K n (v.key p) = some p := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨a,b⟩ := v.sound _ _ e;rw [e,v.agree a.short.1 d.short.1 b]

end Side
end R5Series.Figure.Gate.Arch
