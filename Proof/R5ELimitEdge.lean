import R5ELimitRemain
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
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
open Powers (Key key AtKey)

theorem chain_cols (p : Data) (n : ℕ) : Figure.cols p <+: Figure.cols (chain p n) := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans (by rw [show chain p (n+1) = peak (chain p n) from rfl,cols];exact ⟨_,rfl⟩)

theorem chain_word (p : Data) (n : ℕ) : p.1 <+: (chain p n).1 := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans ⟨[4,5],rfl⟩

namespace Global

theorem nine_bound (K : ℕ) : roof (N K) ≤ Y K := by
  obtain ⟨t,b,k,r⟩ := endpoint K
  apply Ordinal.iSup_le;intro n;apply le_of_lt
  obtain ⟨s,x,e,d,f,_⟩ := (highChain (.inr rfl) (Powers.at_nine K) n).1
  obtain ⟨u,l⟩ := chain_word (key .nine (K+1)) n
  rw [e] at l;symm at l
  have z : rho s < rho t := by
    change s.val.val = _ at l
    rw [R5Global.less,l,r];exact .cons (.cons (.cons (.cons (.rel (by decide : 4 < 5)))))
  rw [d.1.1.info.2,← core t,(Level.slice b).rank] at z
  exact f.symm.trans_lt ((Level.exponent (K:=K+1) z).trans_eq k)

open TBMS.Native in
theorem eight_bound (K : ℕ) : roof (M K) < N K := by
  have b : R (Ord.V (K+1) 3) < N K := by rw [N,← nine_eq];exact nine_strict K 3
  apply lt_of_le_of_lt _ b
  apply Ordinal.iSup_le;intro n;apply le_of_lt
  obtain ⟨s,x,e,_,f,_⟩ := (highChain (.inl rfl) (Powers.at_eight K) n).1
  obtain ⟨u,l⟩ := chain_cols (key .eight (K+1)) n
  rw [e] at l;symm at l
  change (code x).columns = Figure.cols (Beyond.eightAt K) ++ u at l
  rw [Beyond.eight_raw] at l
  change (code x).columns = (code (Ord.V (K+1) 2)).columns ++ u at l
  rw [← f,R5PointAnchor.code_lt,ExprLt,TBMS.Native.cmp,expr_comparators,l,Ord.codeV,Ord.codeV,
    Expr.columns,Expr.columns,List.append_assoc]
  generalize (code (Ord.Jk (K+1))).columns = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl];exact ih
theorem limits (h : a = M K ∨ a = N K) : M K ≤ a ∧ Base a ∧ roof a < Level.root (K+1) ∧
    roof a ≠ N K := by
  rcases h with rfl|rfl
  · exact ⟨le_rfl,.inr (Ord.Vfixed _ 1),(eight_bound K).trans ((Beyond.gap_nine K).2.trans (Layers.above K).2),
      (eight_bound K).ne⟩
  exact ⟨(Beyond.gap_nine K).1.le,.inr (Beyond.fixed_nine K),(nine_bound K).trans_lt (Layers.above _).2,(lower (N K) 0).ne'⟩


theorem no_gap (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (l : a ≤ index s) (u : index s < roof a) : ¬ Remain s.val.val := by
  intro r
  rcases l.eq_or_lt with z|z
  · exact Eps.Global.no_gap h b l (z.symm.trans_lt (gt _)) (old_y r)
  exact u.not_ge (roofLeast ((remaining b).mp r).2 z)

theorem edge_missing (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (k : index s = roof a) : Remain s.val.val := by
  obtain ⟨l,_,d,r⟩ := limits h
  have p := l.trans_lt (lower a 0)
  have z := roofDouble a
  have t := Powers.Global.fix_residual z.1.1 z.1.2.1
  rw [remaining b,Eps.Global.remaining b,Powers.Global.remaining b,Beyond.remaining b,k]
  refine ⟨⟨⟨⟨Beyond.large_core b (k ▸ t.1) (k ▸ t.2.1),t,Beyond.away t ((Higher.bound _).2.trans p),
    d,p.ne',r,fun u => (p.not_gt u).elim⟩,Powers.least _ z.1.2.1,?_,?_⟩,z.1⟩,z⟩
  all_goals exact fun g => epsilonAbove_le g z.1.2.1
theorem first_missing (h : a = M K ∨ a = N K) :
    (∀ t : GeneratedExpr, Window (K+1) t.val.val → a ≤ index t → index t < roof a → ¬ Remain t.val.val) ∧
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = roof a ∧
      Remain s.val.val ∧ RemainB x.val.val ∧ sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  obtain ⟨s,b,k⟩ := Level.of_lt ((limits h).2.2.1.trans (ltJ _))
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have t := edge_missing h b k
  exact ⟨fun _ => no_gap h,s,x,b,e,k,t,(remain_iff e).mp t,double_none b e t⟩

theorem not_full (h : a = M K ∨ a = N K) (l : roof a < o) : ¬ Full (K+1) o := by
  obtain ⟨_,_,b,e,k,t,_⟩ := (first_missing h).2
  exact fun f => reject b e t (success b e (f _ (k.trans_lt l))).1


theorem strictY : {s : GeneratedExpr | Remain s.val.val} ⊂ {s : GeneratedExpr | Eps.Global.Remain s.val.val} := by
  obtain ⟨s,_,a,e,_,b,_,_,_,h⟩ := repaired (a:=M 0) (.inl rfl)
  exact ⟨fun _ => old_y,fun g => reject a e (g (a:=s) b) h.1⟩

theorem strictB : {x : Cut | RemainB x.val.val} ⊂ {x : Cut | Eps.Global.RemainB x.val.val} := by
  obtain ⟨_,x,a,e,_,_,b,_,_,h⟩ := repaired (a:=M 0) (.inl rfl)
  exact ⟨fun _ => old_b,fun g => reject a e ((remain_iff e).mpr (g (a:=x) b)) h.1⟩

end Global
end R5Global.Layers.ELimit
