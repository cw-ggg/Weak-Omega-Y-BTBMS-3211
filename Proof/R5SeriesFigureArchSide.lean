import R5SeriesFigureArchBatch

/-! 两侧独立读数。每个输入以本侧长度限制路径和指标递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open BTBMS (Forest)

structure Side (α : Type) extends old : Fall.Side α where
  more : α → α → Bool
  get : α → α → α
  count : α → α → ℕ
  back : Bool → α → α → α
  head_ok : ∀ {K s b c ls z n t}, Located K s b (c::ls) z n t →
    more (key (Wave.peak s)) (key t) = true ∧ get (key s) (key t) = key c
  last_ok : ∀ {K s b z n t}, Located K s b [] z n t →
    more (key (Wave.peak s)) (key t) = false ∧ count (key s) (key t) = n
  size_peak : ∀ s, size (key (peak s)) = size (key s) + 2
  budget : ∀ {K s b ls z n t}, Located K s b ls z n t → size (key s) + ls.length ≤ size (key t)
  lower : ∀ {K s b ls z n t}, Located K s b ls z n t → ∀ c ∈ ls, size (key c) < size (key t)
  smaller : ∀ {K j r n p q z c ls δ}, Seat K j r p q ls z → Index K c → c.2 < (four (row z n)).2 →
    δ = true → size (key c) < size (key (project δ (row z n) c))
  recovered : ∀ {K j r n p q z c ls δ}, Seat K j r p q ls z → Index K c → c.2 < (four (row z n)).2 →
    back δ (key (row z n)) (key (project δ (row z n) c)) = key c

namespace Side

def weak : Side (List ℕ) where
  old := Batch.weakSide
  more x y := decide (x ≤ y)
  get := outY
  count := countY
  back := backY
  head_ok w := ⟨decide_eq_true w.front.1,w.index.1⟩
  last_ok w := ⟨decide_eq_false w.last.1.not_ge,w.counts.1⟩
  size_peak s := by change (s.1 ++ [4,6]).length = _;rw [List.length_append];rfl
  budget w := w.budget.1
  lower w c h := (w.all_smaller c h).1
  smaller v d l := (v.sizes _ d l).2.2.1
  recovered := by
    intro K j r n p q z c ls δ v d l
    have k := congrArg Prod.fst (v.restore_project δ d l);exact k

def ordinary : Side Forest where
  old := Batch.ordinarySide
  more x y := decide (x ≤ y)
  get := outB
  count := countB
  back _ := backB
  head_ok w := ⟨decide_eq_true w.front.2,w.index.2⟩
  last_ok w := ⟨decide_eq_false w.last.2.not_ge,w.counts.2⟩
  size_peak s := by change (peak s).2.cols.length = s.2.cols.length+2;simp [peak,BTBMS.Tree.cols]
  budget w := by have k := w.budget.2;rw [Nest.Floor.wide,Nest.Floor.wide] at k;exact k
  lower w c h := by have k := (w.all_smaller c h).2;rw [Nest.Floor.wide,Nest.Floor.wide] at k;exact k
  smaller v d l h := by
    have k := (v.sizes true d l).2.2.2;rw [Nest.Floor.wide,Nest.Floor.wide] at k;subst_vars;exact k
  recovered := by
    intro K j r n p q z c ls δ v d l
    have k := congrArg Prod.snd (v.restore_project δ d l);exact k

variable {α : Type}

theorem place (v : Side α) (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (w : Read j p (pack j r p q) t) :
    v.index (v.key t) = j ∧ v.head (v.key t) = p ∧ v.body (v.key t) = v.key q ∧
      v.size (v.key (pack j r p q)) = j+v.size (v.key q) := by
  obtain ⟨i,b,e⟩ := v.read_at w
  obtain ⟨_,_,x,h⟩ := v.read a g d.short.1 l
  exact ⟨i,b,e.trans x,h⟩

end Side
end R5Series.Figure.Gate.Arch
