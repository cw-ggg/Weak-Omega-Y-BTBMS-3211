import R5SeriesFigureArchEdges

/-! 沿任意多段向右移，每一步的本侧读法和缩短不等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Grid (dbl)
open TBMS.Native (Column)
open BTBMS (Forest)

def countY (s t : List ℕ) := Wave.count 4 t s.length

def countB (s t : Forest) := Wave.count (Column.snoc (.snoc .nil 1 .nil) 1 .nil)
  (R4Validity.enc t).columns s.cols.length

structure Located (K : ℕ) (s b : Data) (ls : List Data) (z : Data) (n : ℕ) (t : Data) : Prop where
  room : Zone K s b
  walk : Walk s b ls z
  mem : ∀ q ∈ ls, Short K q
  real : Real K t
  low : (row z n).2 ≤ t.2
  high : t.2 < (four (row z n)).2
  top : t.2 < (Ord.V (K+1) 2).val.val

theorem Seat.locate (v : Seat K j r p q ls z) (e : Real K t) (l : (row z n).2 ≤ t.2)
    (h : t.2 < (four (row z n)).2) : Located K (pack j r p q) (boundAt j r p q) ls z n t :=
  ⟨v.start,v.walk,v.mem,e,l,h,h.trans (v.cap_four _)⟩

namespace Located
variable (w : Located K s b ls z n t)
include w

theorem jump : Cycle.Jump K z := by obtain ⟨_,h⟩ := w.walk.zone w.room w.mem;exact h.jump

theorem before : s.2 ≤ t.2 := (w.walk.le w.room w.mem n).trans w.low

theorem short : Short K s := ⟨.matched w.room.jump.matched.1,w.before.trans_lt w.top⟩

theorem after : t.1 < (peak s).1 ∧ t.2 < (peak s).2 := by
  have j0 := w.high;rw [← row_succ] at j0
  obtain ⟨a0,b0⟩ := w.walk.lt w.room w.mem (n+1)
  exact ⟨(w.real.upper (w.jump.floor _).matched.1 j0).trans a0,j0.trans b0⟩

theorem sizes : s.1.length ≤ t.1.length ∧ width s ≤ width t := by
  have f := w.room.jump.matched.1
  rcases w.before.eq_or_lt with e|e
  · rw [w.real.eq f e];exact ⟨le_rfl,le_rfl⟩
  have l : s.1 < t.1 := by
    rcases w.real with m|m
    · exact (lt f.rank m).mpr e
    exact ((Index.matched f).lt m).mpr e
  have d0 := rest l w.after.1 e w.after.2 (Nat.zero_lt_one)
  exact ⟨d0.word.le,d0.width.le⟩

omit w
variable (h : Located K s b (q::ls) z n t)
include h

theorem first : Short K q := h.mem _ List.mem_cons_self

theorem limit : q.2 < b.2 := by cases h.walk with | more l _ => exact l

theorem next : Located K (roof s q) (bump q) ls z n t := by
  cases h.walk with
  | more l v => exact ⟨h.room.enter h.first l,v,fun a e => h.mem a (List.mem_cons_of_mem _ e),h.real,h.low,h.high,h.top⟩

theorem front : (Wave.peak s).1 ≤ t.1 ∧ (Wave.peak s).2 ≤ t.2 := by
  have f := (h.room.allows h.first h.limit).head
  have g := f.down (short_unit _) (unit_le h.first)
  have l : (Wave.peak s).2 ≤ t.2 := by
    rw [← roof_unit _ K];exact (le_of_not_gt (mt (mono f g).mp (unit_le h.first).not_gt)).trans h.next.before
  exact ⟨h.real.lower h.room.jump.matched.2 l,l⟩

theorem cut : takeY s.1 t.1 = (roof s q).1 ∧ takeB s.2 t.2 = (roof s q).2 := by
  have f := (h.room.allows h.first h.limit).head
  have d0 : t = roof s q ∨ Rest (width s) 5 (roof s q) t := by
    rcases h.next.before.eq_or_lt with e|e
    · exact .inl (h.real.eq f.matched e).symm
    have w0 : (roof s q).1 < t.1 := by
      rcases h.real with m|m
      · exact (lt f.matched.rank m).mpr e
      exact ((Index.matched f.matched).lt m).mpr e
    exact .inr (rest w0 h.next.after.1 e h.next.after.2 h.short.1.positive)
  exact ⟨edge_Y f d0,edge_B f d0⟩

theorem index : outY s.1 t.1 = q.1 ∧ outB s.2 t.2 = q.2 :=
  ⟨undoY h.short h.first h.cut.1,undoB h.cut.2⟩

theorem decrease : q.1.length < t.1.length ∧ width q < width t := by
  obtain ⟨u,v⟩ := h.next.sizes
  have k := roof_len h.first s
  have g := (Zero.lower h.short).1
  rw [roof_width] at v;exact ⟨by omega,by omega⟩

omit h
variable (o : Located K s b [] z n t)
include o

theorem end_eq : z = s := by cases o.walk;rfl

theorem last : t.1 < (Wave.peak s).1 ∧ t.2 < (Wave.peak s).2 := by
  have h0 := o.high;rw [← row_succ,o.end_eq] at h0
  have k := h0.trans (o.room.jump.under _)
  exact ⟨o.real.upper o.room.jump.matched.2 k,k⟩

theorem counts : countY s.1 t.1 = n ∧ countB s.2 t.2 = n := by
  obtain rfl := o.end_eq
  have f := o.room.jump.floor n
  obtain ⟨d0,k⟩ := Wave.legY (o.real.lower f.matched.1 o.low) (o.real.upper f.matched.2 o.high)
  obtain ⟨u,v⟩ := Wave.legB o.low o.high
  rw [row_len] at d0 k;rw [row_width] at u v
  refine ⟨Wave.counted d0 k,?_⟩
  rw [countB,← Nest.Floor.wide,← show (cols z).length = width z from rfl]
  rw [Wave.row_cols] at u v;exact Wave.counted (d:=cols z) (c:=dbl 0 0) u v

end Located
end R5Series.Figure.Gate.Arch
