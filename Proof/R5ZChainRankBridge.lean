import R5ZChainRankBridgeFamily
import R5ZChainRankBridgeAddress

/-! 全部 d,n 的两侧原生插入。任取各层支号均保留原上确界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.RankBridge
open R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5WEqualityWindow (termRank)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Ordinal
noncomputable section

theorem weak_peak (d n : ℕ) : ∃ t : GeneratedExpr, t.val.val = sequence d n ++ [4,5] ∧
    rho t = Eps.ceilingE (rho (branch d n)) ∧
    ∀ k, (OmegaY.PTO.child t k).val.val = sequence d n ++ List.replicate (k+1) 4 ∧
      rho (OmegaY.PTO.child t k) = Eps.stage (rho (branch d n)) (k+1) := by
  let x := R5WEquality.iso (branch d n)
  have a : R x = rho (branch d n) := R5HighIntegrate.rank _ _
  have m : 2 ∈ (branch d n).val.val := by rw [formula,sequence];exact List.mem_append_left _ (by simp)
  obtain ⟨t,y,s⟩ := extend m a.symm (a.symm ▸ branch_closed d n)
  refine ⟨t,by rw [s.weak,formula],by rw [s.equal,s.value,a],fun k => ⟨?_,?_⟩⟩
  · rw [s.digits,formula]
  rw [(s.ranks k).1,(s.ranks k).2,a]

theorem ordinary_peak (d n : ℕ) : ∃ y : Cut,
    (R5PointAnchor.code y).columns = (R5PointAnchor.code (ordinary d n)).columns ++
      [R5PointAnchor.duo,R5PointAnchor.bare 3] ∧ R y = Eps.ceilingE (R (ordinary d n)) ∧
    ∀ k, (R5PointAnchor.code (child y k)).columns = (R5PointAnchor.code (ordinary d n)).columns ++
      List.replicate (k+1) R5PointAnchor.duo ∧ R (child y k) = Eps.stage (R (ordinary d n)) (k+1) := by
  obtain ⟨s,a,_⟩ := branch_window d n
  have f := ordinary_limitE d n
  have l := (ord_below d n).trans (anchors d).2
  have z : Eps.At d (raw s (ordinary d n)) (R (ordinary d n)) := ⟨_,_,rfl,a,rfl,.inr f.2.1⟩
  obtain ⟨r,y,e,_,k,_⟩ := (ELimit.reached z (.inr f) l).1
  obtain ⟨_,_,_,c⟩ := ELimit.children z (ELimit.below (K:=d) l).le e
  refine ⟨y,?_,k,fun j => ⟨?_,?_⟩⟩
  · have w : R5Series.Figure.width (raw s (ordinary d n)) = 2 := width_two d _
    have b := ELimit.codeB.mp (show y.val.val = (ELimit.peak (raw s (ordinary d n))).2 from
      (congrArg Prod.snd e).symm)
    rw [w] at b;exact b
  · have q := Eps.tower_b (raw s (ordinary d n)) (j+1)
    rw [c j] at q;exact q
  obtain ⟨_,_,u,_,q,_⟩ := z.all (ELimit.below (K:=d) l).le (j+1)
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj (u.symm.trans (c j));exact q

theorem stage_between {a b : Ordinal.{0}} (f : Eps.Limit b) (l : a < b) (n : ℕ) :
    a < Eps.stage a (n+1) ∧ Eps.stage a (n+1) < b := by
  refine ⟨?_,(Eps.strict _ _).trans_le (Eps.least f l)⟩
  induction n with
  | zero => exact OneY.PairPTO.epsilonAbove_lt _
  | succ n ih => exact ih.trans (OneY.PairPTO.epsilonAbove_lt _)

def weakNode (d n : ℕ) := (weak_peak d n).choose
def ordinaryNode (d n : ℕ) := (ordinary_peak d n).choose

theorem interposed (d n k j : ℕ) :
    (rho (branch d n) < rho (OmegaY.PTO.child (weakNode d n) k) ∧
      rho (OmegaY.PTO.child (weakNode d n) k) < rho (branch d (n+1))) ∧
    (R (ordinary d n) < R (child (ordinaryNode d n) j) ∧
      R (child (ordinaryNode d n) j) < R (ordinary d (n+1))) := by
  rw [weakNode,ordinaryNode,((weak_peak d n).choose_spec.2.2 k).2,((ordinary_peak d n).choose_spec.2.2 j).2]
  exact ⟨stage_between (branch_closed d _) (branch_inc d (Nat.lt_succ_self _)) _,
    stage_between (ordinary_limitE d _) (ordinary_inc d (Nat.lt_succ_self _)) _⟩

theorem subfamilies (d : ℕ) (k j : ℕ → ℕ) :
    (⨆ n, rho (OmegaY.PTO.child (weakNode d n) (k n))) = rho (native d) ∧
    (⨆ n, R (child (ordinaryNode d n) (j n))) = termRank d := by
  rw [← branch_limit,← ordinary_limit]
  have b (n : ℕ) := interposed d n (k n) (j n)
  constructor
  · exact le_antisymm (Ordinal.iSup_le fun n => (b n).1.2.le.trans (Ordinal.le_iSup _ (n+1)))
      (Ordinal.iSup_le fun n => (b n).1.1.le.trans (Ordinal.le_iSup _ n))
  exact le_antisymm (Ordinal.iSup_le fun n => (b n).2.2.le.trans (Ordinal.le_iSup _ (n+1)))
    (Ordinal.iSup_le fun n => (b n).2.1.le.trans (Ordinal.le_iSup _ n))

theorem reflect_order (d n e m k : ℕ) :
    rho (OmegaY.PTO.child (weakNode d n) k) < R (child (ordinaryNode e m) k) ↔
      rho (branch d n) < R (ordinary e m) := by
  rw [weakNode,ordinaryNode,((weak_peak d n).choose_spec.2.2 k).2,((ordinary_peak e m).choose_spec.2.2 k).2]
  have h {a b : Ordinal.{0}} (f : Eps.Limit b) (l : a < b) : Eps.stage a (k+1) < Eps.stage b (k+1) := by
    have p := (stage_between f l k).2
    exact p.trans (stage_between (Eps.limit b) (Eps.strict b 0) k).1
  refine ⟨fun l => ?_,h (ordinary_limitE _ _)⟩
  by_contra! z
  rcases z.eq_or_lt with q|q
  · rw [q] at l;exact lt_irrefl _ l
  exact l.asymm (h (branch_closed _ _) q)
end
end R5ZChain.RankBridge
