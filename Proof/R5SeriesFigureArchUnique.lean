import R5SeriesFigureArchLocated

/-! 两侧输入均唯一确定所有原指标、路径终点及最后的 ε 段数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
namespace Located
variable {ls' : List Data}

theorem unique (h : Located K s b ls z n t) (f : Located K s b ls' a m t) :
    ls = ls' ∧ z = a ∧ n = m := by
  induction ls generalizing s b ls' with
  | nil =>
    cases ls' with
    | nil => exact ⟨rfl,h.end_eq.trans f.end_eq.symm,h.counts.1.symm.trans f.counts.1⟩
    | cons => exact (h.last.1.not_ge f.front.1).elim
  | cons q ls ih =>
    cases ls' with
    | nil => exact (f.last.2.not_ge h.front.2).elim
    | cons c ls' =>
      have u : q.1 = c.1 := h.index.1.symm.trans f.index.1
      obtain rfl : q = c := Prod.ext u (h.index.2.symm.trans f.index.2)
      obtain ⟨rfl,l⟩ := ih h.next f.next;exact ⟨rfl,l⟩

theorem all_smaller (h : Located K s b ls z n t) : ∀ q ∈ ls, q.1.length < t.1.length ∧ width q < width t := by
  induction ls generalizing s b with
  | nil => simp
  | cons q ls ih =>
    intro c g;rcases List.mem_cons.mp g with rfl|m
    · exact h.decrease
    exact ih h.next c m

theorem base (h : Located K s b ls z n t) : z.1.length ≤ t.1.length ∧ width z ≤ width t := by
  obtain ⟨_,f⟩ := h.walk.zone h.room h.mem
  exact (show Located K z _ [] z n t from ⟨f,.stay _ _,by simp,h.real,h.low,h.high,h.top⟩).sizes

theorem budget (h : Located K s b ls z n t) : s.1.length+ls.length ≤ t.1.length ∧ width s+ls.length ≤ width t := by
  induction ls generalizing s b with
  | nil => exact h.sizes
  | cons q ls ih =>
    obtain ⟨u,v⟩ := ih h.next
    rw [roof_width] at v
    have y := roof_len h.first s;have w := (Zero.lower h.first).1
    rw [List.length_cons];exact ⟨by omega,by omega⟩

end Located

theorem Seat.position (v : Seat K j r p q ls z) (e : Real K t) (l : (row z n).2 ≤ t.2)
    (u : t.2 < (four (row z n)).2) : Read j p (pack j r p q) t := by
  have k := v.locate e l u;exact (known v.mark e k.before k.after.2.le).1

theorem Seat.at_row (v : Seat K j r p q ls z) (n : ℕ) :
    Located K (pack j r p q) (boundAt j r p q) ls z n (row z n) :=
  v.locate (.inr (v.short n).1) le_rfl (by rw [← row_succ];exact v.jump.step _)

theorem Seat.at_project (v : Seat K j r p q ls z) (δ : Bool) (d0 : Index K c) (l : c.2 < (four (row z n)).2) :
    Located K (pack j r p q) (boundAt j r p q) ls z n (project δ (row z n) c) := by
  obtain ⟨e,a0,b0⟩ := v.bounds δ d0 l;exact v.locate e a0.le b0

theorem unique (u : Roof K j r p) (g : 0 < r) (m0 : Short K q) (l : q.2 < p.2)
    (e : Real K t) (h : (pack j r p q).2 ≤ t.2) (k : t.2 < (peak (pack j r p q)).2) :
    ∃! c : List Data × Data × ℕ, Seat K j r p q c.1 c.2.1 ∧
      (row c.2.1 c.2.2).2 ≤ t.2 ∧ t.2 < (four (row c.2.1 c.2.2)).2 := by
  obtain ⟨ls,z,n,x,y,a0,b0⟩ := split u g m0 l e h k
  have w : Seat K j r p q ls z := ⟨u,g,m0,l,x,y⟩
  refine ⟨(ls,z,n),⟨w,a0,b0⟩,?_⟩
  rintro ⟨ls',v,m⟩ ⟨o,i0,j0⟩
  obtain ⟨c0,c1,c2⟩ := (o.locate e i0 j0).unique (w.locate e a0 b0)
  exact Prod.ext c0 (Prod.ext c1 c2)

end R5Series.Figure.Gate.Arch
