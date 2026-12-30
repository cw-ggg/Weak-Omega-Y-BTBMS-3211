import R5BeyondTotal
/-! 非平凡局部余类的统一间距。低于任一余类点的 ω 次有限迭代均严格在下。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}

noncomputable abbrev scale : Ordinal.{0} := ω ^ (ω : Ordinal.{0})

theorem away (a : Closure.Residual v) (l : o < v) : o * scale ≤ v := by
  have z : (⨆ n : ℕ, ω ^ (n : Ordinal.{0})) = scale := by
    rw [← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.iSup_natCast]
  rcases (show 0 ≤ o from bot_le).eq_or_lt with e|e
  · rw [← e,zero_mul];exact zero_le
  rw [← z,(isNormal_mul_right e).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le;intro n;apply le_of_lt
  induction n with
  | zero => simpa using l
  | succ n ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one,opow_succ,← mul_assoc]
    exact (Ordinary.principal_le ih a.2.1).lt_of_ne (Ne.symm (a.2.2 _))

theorem minimum (a : Closure.Residual v) : scale ≤ v := by simpa using away a a.1

theorem resid (v : Window K s.val.val) (b : Higher.Rest s.val.val) :
    CoreY s.val.val ↔ Closure.Residual (index s) := by
  have u : Can s.val.val := by unfold Can tag;rw [Power.tier v];exact v
  have k := checked_rest b u
  have h : Check K s.val.val := by rw [← show tag s.val.val = K from Power.tier v];exact k
  have p := (first v).mp h.2
  obtain ⟨x,m,_⟩ := OmegaY.PTO.below (Level.bounded v)
  let y := R5WEquality.iso x
  have d : R y = index s := (R5HighIntegrate.rank R5WEquality.iso _).trans m
  have a : Inner K (raw s y) := inner_of ⟨s,y,rfl,p.trans_eq d.symm,by
    rw [← core,(Level.slice v).rank,d]⟩ (d.trans_lt (Level.bounded v))
  have g : 1 < index s := by
    refine (show 1 ≤ index s by simpa using Order.succ_le_iff.mpr p).lt_of_ne ?_
    intro e
    obtain ⟨z,f,j⟩ := Figure.Gate.unit_value K
    obtain rfl : z = y := Figure.Gate.Anchor.eq_rank (j.trans (e.trans d.symm))
    have m := (a.1.1.equal (Figure.Gate.short_unit K).1).mpr f.symm
    exact b.1.1.1.1.2.2 [1,K+4] m
  rw [core_y a,d,Closure.Residual,and_iff_right g]

theorem local_gap (v : Window K s.val.val) : Rest s.val.val ↔
    Higher.Rest s.val.val ∧ Closure.Residual (index s) := by
  have u : Can s.val.val := by unfold Can tag;rw [Power.tier v];exact v
  rw [Rest,imp_iff_right u];exact and_congr_right (resid v)

theorem gap (v : Window (K+1) s.val.val) : Rest s.val.val ↔
    Closure.Core s.val.val ∧ Closure.Residual (index s) ∧ Higher.Five K * scale ≤ index s ∧
      index s < Level.root (K+1) ∧ (index s < Higher.M K → Higher.Miss K (changeY K s.val.val)) := by
  rw [local_gap v,Higher.gap v]
  have l : Higher.Five K < Higher.Five K * ω := by
    simpa using (isNormal_mul_right (Higher.five_form K).short.1.info.1).strictMono one_lt_omega0
  constructor
  · rintro ⟨⟨c,m,b⟩,d⟩;exact ⟨c,d,away d (l.trans_le m),b⟩
  rintro ⟨c,d,m,b⟩
  exact ⟨⟨c,le_trans (mul_le_mul_right (Ordinal.right_le_opow _ one_lt_omega0) _) m,b⟩,d⟩

end R5Global.Layers.Beyond
