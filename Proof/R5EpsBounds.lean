import R5EpsOmega
/-! 在有限层的双侧严格界中分别插入一条 ε 链。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}
open Higher (M)
open Beyond (N)
open Powers (Key key at_one at_eight at_nine)

theorem initial_bound (K : ℕ) : ceilingE 1 ≤ J K := by
  obtain ⟨t,b,k,r⟩ := Exponents.Tier.endpoint K
  apply (At.key (at_one (K+1)) (.inl rfl)).byWord b k
  intro n;rw [tower_y,r];cases n with
  | zero => exact .cons (.cons (.cons .nil))
  | succ n => rw [List.replicate_succ];exact .cons (.cons (.cons (.rel (by omega : 4 < K+6))))

theorem nine_bound (K : ℕ) : ceilingE (N K) ≤ Y K := by
  obtain ⟨t,b,k,r⟩ := endpoint K
  apply (At.key (at_nine K) (.inr (Beyond.fixed_nine K))).byWord b k
  intro n;rw [tower_y,r];exact .cons (.cons (.cons (.cons (.rel (by decide : 4 < 5)))))

open TBMS.Native in
theorem cap_less (K n : ℕ) {x : Cut} (m : tower (key .eight (K+1)) n = raw s x) :
    R x < R (Ord.V (K+1) 3) := by
  have b : (code x).columns = (code (Ord.V (K+1) 2)).columns ++ List.replicate n duo := by
    change Figure.cols (raw s x) = _
    rw [← m,tower_b];change Figure.cols (Beyond.eightAt K) ++ _ = _
    rw [Beyond.eight_raw];rfl
  rw [R5PointAnchor.code_lt,ExprLt,TBMS.Native.cmp,expr_comparators,b,Ord.codeV,Ord.codeV,
    Expr.columns,Expr.columns,List.append_assoc]
  generalize (code (Ord.Jk (K+1))).columns = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl];exact ih

theorem eight_bound (K : ℕ) : ceilingE (M K) < N K := by
  have b : R (Ord.V (K+1) 3) < N K := by rw [N,← nine_eq];exact nine_strict K 3
  apply lt_of_le_of_lt _ b
  have w := At.key (at_eight K) (.inr (Ord.Vfixed _ 1))
  have k := (b.trans ((Beyond.gap_nine _).2.trans (Layers.bound _))).le
  exact Ordinal.iSup_le fun n => (w.upper k (fun j _ _ e _ => cap_less _ j e) n).2.le

theorem limits (h : a = M K ∨ a = N K) : M K ≤ a ∧ Base a ∧ ceilingE a < Level.root (K+1) ∧
    ceilingE a ≠ N K := by
  rcases h with rfl|rfl
  · exact ⟨le_rfl,.inr (Ord.Vfixed _ 1),(eight_bound K).trans ((Beyond.gap_nine K).2.trans (above K).2),
      (eight_bound K).ne⟩
  exact ⟨(Beyond.gap_nine K).1.le,.inr (Beyond.fixed_nine K),(nine_bound K).trans_lt (above _).2,(gt _).ne'⟩

theorem ltJ (K : ℕ) : Level.root K < J K := by
  change rho (OmegaY.PTO.root (K+2)) < _
  rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];exact .cons (.cons .nil)

namespace Global

theorem initial (K : ℕ) : Full K (ceilingE 1) := by
  rw [full_iff (initial_bound K)];intro v l b;exact (l.not_ge (least b b.1)).elim

theorem tail (c : Covered K a) (h : ceilingE a ≤ J K) : Full K (ceilingE a) ↔ Full K a := by
  refine ⟨fun f v l => f _ (l.trans (gt _)),fun f => (full_iff h).mpr ?_⟩
  intro v l b
  rcases lt_trichotomy v a with t|t|t
  · exact f _ t
  · rw [t];exact c
  exact (l.not_ge (least b t)).elim

theorem stages (m : Base a) (c : Covered K a) (h : ceilingE a ≤ J K) (n : ℕ) :
    Base (stage a n) ∧ Covered K (stage a n) := by
  induction n with
  | zero => exact ⟨m,c⟩
  | succ n ih => exact ⟨.inr (epsilonAbove_fixed _),successor ih.1 ih.2 ((strict a (n+1)).trans_le h)⟩

theorem high (h : a = M K ∨ a = N K) : Covered (K+1) a := by
  obtain ⟨_,m⟩ := Powers.at_high h
  exact covered_old (Powers.Global.local_cover m.cover)

theorem finite_tower (h : a = M K ∨ a = N K) (n : ℕ) : Covered (K+1) (stage a n) :=
  (stages (limits h).2.1 (high h) ((limits h).2.2.1.trans (ltJ _)).le n).2

theorem along (h : a = M K ∨ a = N K) (n : ℕ) (c : Covered (K+1) o) (b : o < stage a (n+1)) :
    Covered (K+1) (stage a n * ω ^ o) := by
  obtain ⟨d,r⟩ := stages (limits h).2.1 (high h) ((limits h).2.2.1.trans (ltJ _)).le n
  exact product d r c b

end Global
end R5Global.Layers.Eps
