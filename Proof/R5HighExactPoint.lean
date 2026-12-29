import R5HighExactGraph

/-! 先在归约词中定位，再读物理字。越界及低于段下端的槽位均没有旧图值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighExact
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function OneY.PairPTO.ACA
open R5HighBody R5HighAux.Old R5WPrices R5WGoodPart R5WChart R5HighPrice
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {D : R5WCode.Decoder (K+1)}
  {A J C : Type} [LinearOrder A] [LinearOrder J] [LinearOrder C]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C}
  {T : Table R D P F K n} {Y : Rows B.H} (u : Actual T Y) (b : Letters P F)

theorem point_iff (d : ℕ) (x : Obj B) (k i : Num B.V) (y : Obj B) :
    let s := R5WInternal.add R (T.start x k d) i
    (∃ t, (F.lo d ≤ T.full x k s ∧ R5WPrices.index R D B.H x (R.S k) s = t) ∧
      b.code (F.strip d (P.height x t)) = y) ↔ Letter b (partAt u.audit d x k i) y := by
  intro s
  change _ ↔ Letter b (F.extract d (T.full x k s)) y
  simp only [Letter,Alphabet.extract,Table.full,form,Alphabet.lo]
  split <;> simp only [WithBot.coe_le_coe,WithBot.map_coe,WithBot.not_coe_le_bot,if_false,
    WithBot.bot_ne_coe,false_and,exists_false]
  split <;> rename_i h <;> simp [h]

theorem exact_iff (j : Fin (K+1)) (x : Y.Occ) (g : Obj B) :
    Exact b (partAt u.audit (K-j.val) x.val.1 x.val.2) g ↔ code u.audit b j.succ x = g := by
  change Exact b (T.segment x.val.1 x.val.2 j) g ↔ _
  rw [← u.tails]
  exact ⟨ext_graph b (exact_code u.audit b j.succ x),fun h => h ▸ exact_code u.audit b j.succ x⟩

end
end R5HighExact
