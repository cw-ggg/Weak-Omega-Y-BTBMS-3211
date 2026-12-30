import R5SeriesFigureArchMaximum

/-! 整个路径的 ε 下标等于按路径次序对 ω 的各指标次幂求和，再加最后的有限项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open Classical
open Ordinal
open scoped Ordinal
variable {c a0 : Data} {ls : List Data} {α : Ordinal.{0}}

def weight (q : Data) : Ordinal.{0} := if h : ∃ t : Cut, q.2 = t.val.val then R h.choose else 0

theorem weight_raw (u : GeneratedExpr) (b : Cut) : weight (raw u b) = R b := by
  have e : ∃ t : Cut, (raw u b).2 = t.val.val := ⟨b,rfl⟩
  have k : b = e.choose := Subtype.ext (Subtype.ext e.choose_spec)
  rw [weight,dif_pos e,← k]

def amount (ls : List Data) := (ls.map (fun q => ω ^ weight q)).sum

theorem amount_cons (q : Data) (ls : List Data) : amount (q::ls) = ω ^ weight q + amount ls := by
  rw [amount,List.map_cons,List.sum_cons];rfl

theorem Holds.cost (h : Holds K s q) (e : weight s = eps α) : weight (roof s q) = eps (α + ω ^ weight q) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,g⟩ := h
  rw [g.eq,weight_raw,weight_raw];rw [weight_raw] at e
  exact price K _ g e

theorem Walk.cost (w : Walk s c ls a0) (h : Zone K s c) (m : ∀ q ∈ ls, Short K q) (e : weight s = eps α) :
    weight a0 = eps (α + amount ls) := by
  induction w generalizing α with
  | stay => simpa only [amount,List.map_nil,List.sum_nil,add_zero] using e
  | more l _ ih =>
    have f := m _ List.mem_cons_self
    rw [amount_cons,← add_assoc]
    exact ih (h.enter f l) (fun t w => m t (List.mem_cons_of_mem _ w)) ((h.allows f l).head.cost e)

theorem Seat.cost (m : Seat K j r p q ls s) (e : weight (pack j r p q) = eps α) (n : ℕ) :
    weight (Wave.row s n) = eps (α + amount ls + n) := by
  have f := m.walk.cost m.start m.mem e
  have h := m.jump
  obtain ⟨_,_,rfl,_⟩ := h.matched.1
  obtain ⟨_,_,g,k⟩ := h.price n
  rw [weight_raw] at f
  rw [g,weight_raw,k,f,finite]

theorem Seat.rank (m : Seat K j r p q ls s) : ∃ α, weight (pack j r p q) = eps α ∧
    (∀ n : ℕ, weight (Wave.row s n) = eps (α + amount ls + n)) := by
  have d0 := m.start.jump.matched.1
  obtain ⟨_,_,e,k⟩ := d0
  obtain ⟨α,l⟩ := coord k.fixed.fixed
  have g : weight (pack j r p q) = eps α := by rw [e,weight_raw,l]
  exact ⟨_,g,m.cost g⟩

end
end R5Series.Figure.Gate.Arch
