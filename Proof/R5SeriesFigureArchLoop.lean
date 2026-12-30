import R5SeriesFigureArchLink

/-! 末单头母项逐次增加相同的完整闭段，所有有限组都严格低于真实母项且共尾。 -/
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
open R5PointAnchor (Live increasing smaller)
variable {m : ℕ} {r0 c : Data}

namespace Source
variable (f : Source K u b a i v z y x)
include f

theorem active : Live (code x) := by
  refine ⟨code z,.nil,i+1,.nil,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj;rw [f.last,TBMS.Native.Expr.columns];rfl

theorem value (n : ℕ) : iterate (raw v z) (raw u b) n = raw (OmegaY.PTO.child y n) (child x n) := by
  induction n with
  | zero => exact f.initial
  | succ n ih =>
    obtain ⟨_,_,k⟩ := f.step n
    rw [iterate_succ,ih,k.eq]

end Source

namespace Loop
variable (d0 : Loop K s q r0)
include d0

theorem all (n : ℕ) : Holds K (iterate s q n) q := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,f⟩ := d0
  obtain ⟨_,_,k⟩ := f.step n
  exact ⟨_,_,_,_,_,_,_,_,f.value n,rfl,k⟩

theorem children (n : ℕ) : next r0 n = iterate s q n := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,f⟩ := d0;rw [raw_next,f.value]

theorem order : StrictMono (fun n => (iterate s q n).2) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,f⟩ := d0
  intro n m h;dsimp;rw [f.value,f.value];exact (Nest.rank_lt _ _).mp (increasing f.active h)

theorem under (n : ℕ) : (iterate s q n).2 < r0.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,f⟩ := d0
  rw [f.value];exact (Nest.rank_lt _ _).mp (smaller f.active.ne n)

theorem cofinal (g : Wave.Real K c) (l : c.2 < r0.2) : ∃ n, c.2 < (iterate s q n).2 := by
  obtain ⟨t,e⟩ := Cycle.ordinary g
  obtain ⟨_,_,_,_,_,_,_,x,rfl,rfl,rfl,f⟩ := d0
  rw [e] at l
  obtain ⟨n,h⟩ := R5PointAnchor.cofinal ((Nest.rank_lt x t).mpr l)
  refine ⟨n+1,?_⟩
  rw [e,f.value];exact (Nest.rank_lt _ _).mp (h.trans_lt (increasing f.active (Nat.lt_succ_self _)))

theorem rank : ∃ y x, r0 = raw y x ∧ (∀ n, iterate s q n = raw (OmegaY.PTO.child y n) (child x n)) ∧
    R x = ⨆ n, R (child x n) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,f⟩ := d0
  exact ⟨_,_,rfl,f.value,R5PointAnchor.rank_limit f.active⟩

end Loop

end
end R5Series.Figure.Gate.Arch
