import R5SeriesFigureArchPartition

/-! 已经完成一串闭段的实际底项，及其全部有限次后继 ε 点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

theorem Walk.preB (w : Walk s b ls z) (v : Zone K s b) (m0 : ∀ q ∈ ls, Short K q) : cols s <+: cols z := by
  induction w with
  | stay => exact List.prefix_rfl
  | @more s b q z ls l _ ih =>
    have f := m0 _ List.mem_cons_self
    refine List.IsPrefix.trans ?_ (ih (v.enter f l) fun a h => m0 a (List.mem_cons_of_mem _ h))
    rw [(v.allows f l).head.columns,Fall.four_cols,List.append_assoc];exact List.prefix_append _ _

theorem Walk.le (w : Walk s b ls z) (v : Zone K s b) (m0 : ∀ q ∈ ls, Short K q) (n : ℕ) :
    s.2 ≤ (row z n).2 := by
  induction w with
  | stay s b =>
    have k : (row s 0).2 ≤ (row s n).2 := v.jump.order.monotone (Nat.zero_le _)
    rw [row_zero] at k;exact k
  | more l _ ih =>
    have f := m0 _ List.mem_cons_self
    exact (lower (v.allows f l).head).le.trans (ih (v.enter f l) fun a h => m0 a (List.mem_cons_of_mem _ h))

theorem Walk.lt (w : Walk s b ls z) (v : Zone K s b) (m0 : ∀ q ∈ ls, Short K q) (n : ℕ) :
    (row z n).1 < (peak s).1 ∧ (row z n).2 < (peak s).2 := by
  cases w with
  | stay =>
    have f := v.jump
    have k := f.under n
    exact ⟨((Gate.lt (f.floor n).matched.1.rank f.matched.2.rank).mpr k).trans
      (by rw [Wave.peak,peak];exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.cons (.rel (by decide : 5 < 6))) _)),by
      rw [← roof_unit _ K] at k;exact k.trans (prefix_ord (v.allows (short_unit _) v.one).head List.prefix_rfl)⟩
  | more l x =>
    have f := m0 _ List.mem_cons_self
    have g := x.preB (v.enter f l) (fun a h => m0 a (List.mem_cons_of_mem _ h))
    refine ⟨prefix_peak f (x.pre.trans (List.prefix_append _ _)),prefix_ord (v.allows f l).head ?_⟩
    rw [Wave.row_cols];exact g.trans (List.prefix_append _ _)

structure Seat (K j r : ℕ) (p q : Data) (ls : List Data) (z : Data) : Prop where
  roof : Roof K j r p
  pos : 0 < r
  cap : Short K q
  low : q.2 < p.2
  walk : Walk (pack j r p q) (boundAt j r p q) ls z
  mem : ∀ c ∈ ls, Short K c

namespace Seat
variable (v : Seat K j r p q ls z)
include v

theorem mark : Mark K j r p (pack j r p q) := marked v.roof v.pos v.cap v.low

theorem start : Zone K (pack j r p q) (boundAt j r p q) := initial_zone v.roof v.pos v.cap v.low

theorem jump : Cycle.Jump K z := by obtain ⟨_,g⟩ := v.walk.zone v.start v.mem;exact g.jump

theorem floor (n : ℕ) : Fall.Floor K (row z n) := v.jump.floor n

theorem le (n : ℕ) : (pack j r p q).2 ≤ (row z n).2 := v.walk.le v.start v.mem n

theorem lt (n : ℕ) : (row z n).2 < (peak (pack j r p q)).2 := (v.walk.lt v.start v.mem n).2

theorem short (n : ℕ) : Short K (row z n) :=
  ⟨.matched (v.floor n).matched.1,(bound v.mark (v.lt n).le).trans (All.double v.roof.good).below⟩

theorem cap_four (n : ℕ) : (four (row z n)).2 < (Ord.V (K+1) 2).val.val := by
  rw [← row_succ];exact (v.short _).2

theorem bounds (δ : Bool) (h : Index K t) (l : t.2 < (four (row z n)).2) :
    Real K (project δ (row z n) t) ∧ (row z n).2 < (project δ (row z n) t).2 ∧
      (project δ (row z n) t).2 < (four (row z n)).2 := by
  cases δ
  · obtain ⟨e,_,k,f⟩ := Fall.point (v.floor n) (v.cap_four n) h l;exact ⟨.inl e,k,f⟩
  obtain ⟨e,k,f⟩ := Fall.raised (v.floor n) h l;exact ⟨.inr e,k,f⟩

end Seat
end R5Series.Figure.Gate.Arch
