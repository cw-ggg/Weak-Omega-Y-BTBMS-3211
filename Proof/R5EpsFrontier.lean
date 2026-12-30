import R5EpsBounds
/-! 前一版拒绝点逐层修复，新的首次双拒位于 ε 后继链的上确界。 -/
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
open Powers (Key key AtKey)
namespace Global
variable {i : Key}

theorem repaired (h : a = M K ∨ a = N K) (m : AtKey i (K+1) a) :
    ∃ s x, Beyond.up (K+1) (four (key i (K+1))) = raw s x ∧ Window (K+1) s.val.val ∧
      rho s = R x ∧ index s = epsilonAbove a ∧ Powers.Global.Remain s.val.val ∧ Powers.Global.RemainB x.val.val ∧
      Powers.Global.sums.toOrdinary s.val.val = none ∧ Powers.Global.sums.toWeak x.val.val = none ∧
      ¬ Remain s.val.val ∧ ¬ RemainB x.val.val ∧ Higher.Success sums (raw s x) := by
  obtain ⟨s,x,d,b,e,k,t,v,u,w⟩ := (Powers.Global.first_missing h m).2
  have r := success b e (by rw [k];exact finite_tower h 1)
  have l : ¬ Remain s.val.val := fun q => reject b e q r.1
  exact ⟨_,_,d,b,e,k,t,v,u,w,l,mt (remain_iff e).mpr l,r⟩

theorem no_gap (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (l : a ≤ index s) (u : index s < ceilingE a) : ¬ Remain s.val.val := by
  intro r
  rcases l.eq_or_lt with z|z
  · exact Powers.Global.no_gap h b l (z.symm.trans_lt (epsilonAbove_lt _)) (old_y r)
  exact u.not_ge (least ((remaining b).mp r).2 z)

theorem edge_missing (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (k : index s = ceilingE a) : Remain s.val.val := by
  obtain ⟨l,_,d,r⟩ := limits h
  have p := l.trans_lt (gt a)
  have z := limit a
  have t := Powers.Global.fix_residual z.1 z.2.1
  rw [remaining b,Powers.Global.remaining b,Beyond.remaining b,k]
  refine ⟨⟨⟨Beyond.large_core b (k ▸ t.1) (k ▸ t.2.1),t,Beyond.away t ((Higher.bound _).2.trans p),
    d,p.ne',r,fun u => (p.not_gt u).elim⟩,Powers.least _ z.2.1,?_,?_⟩,z⟩
  all_goals exact fun g => epsilonAbove_le g z.2.1

theorem first_missing (h : a = M K ∨ a = N K) :
    (∀ t : GeneratedExpr, Window (K+1) t.val.val → a ≤ index t → index t < ceilingE a → ¬ Remain t.val.val) ∧
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = ceilingE a ∧
      Remain s.val.val ∧ RemainB x.val.val ∧ sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  obtain ⟨s,b,k⟩ := Level.of_lt ((limits h).2.2.1.trans (ltJ _))
  let x := R5WEquality.iso s
  have e : rho s = R x := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have t := edge_missing h b k
  exact ⟨fun _ => no_gap h,s,x,b,e,k,t,(remain_iff e).mp t,double_none b e t⟩

theorem not_full (h : a = M K ∨ a = N K) (l : ceilingE a < o) : ¬ Full (K+1) o := by
  obtain ⟨_,_,b,e,k,t,_⟩ := (first_missing h).2
  exact fun f => reject b e t (success b e (f _ (k.trans_lt l))).1

theorem to_limit (h : a = M K ∨ a = N K) : Full (K+1) (ceilingE a) ↔ Full (K+1) a :=
  tail (high h) ((limits h).2.2.1.trans (ltJ _)).le

theorem proper : {p | Powers.Global.Domain Beyond.source p} ⊂ {p | Domain Beyond.source p} := by
  refine ⟨fun _ => extend,?_⟩
  obtain ⟨s,x,_,_,_,_,_,_,b,_,_,_,u⟩ := repaired (a:=M 0) (.inl rfl) (Powers.at_eight 0)
  intro h
  have a : Powers.Global.sums.toOrdinary s.val.val = some x.val.val :=
    (Powers.Global.graph _ _ _).mpr (h (show Domain Beyond.source (raw s x) from (graph _ _ _).mp u.1))
  rw [b] at a;contradiction

theorem strictY : {s : GeneratedExpr | Remain s.val.val} ⊂ {s : GeneratedExpr | Powers.Global.Remain s.val.val} := by
  obtain ⟨s,_,_,_,_,_,b,_,_,_,h,_⟩ := repaired (a:=M 0) (.inl rfl) (Powers.at_eight 0)
  exact ⟨fun _ => old_y,fun g => h (g (a:=s) b)⟩

theorem strictB : {x : Cut | RemainB x.val.val} ⊂ {x : Cut | Powers.Global.RemainB x.val.val} := by
  obtain ⟨_,x,_,_,_,_,_,b,_,_,_,h,_⟩ := repaired (a:=M 0) (.inl rfl) (Powers.at_eight 0)
  exact ⟨fun _ => old_b,fun g => h (g (a:=x) b)⟩

end Global
end R5Global.Layers.Eps
