import R5ZChainRankBridgeStep

/-! 纯链的非空高度使所在点为 ε 极限。连续两个这样的链点之间可放任意多次 ε 极限。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.RankBridge
open R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5WEqualityWindow (atTerm termRank)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5ZCheck.Chain (encoded height_cons height_nil)
open KCheck.UnderK.Second LetterHeight
variable {x y : Cut} {v t : GeneratedExpr} {d n : ℕ}

theorem last_nonempty (ds : List ℕ) (d e : ℕ) : Eps.LastB (R5ZCheck.Chain.ordinary (d::ds) e) := by
  rw [Eps.LastB,R5Global.Level.RawClean,encoded,height_cons]
  simp [wrap,row,TBMS.Native.Expr.columns,TBMS.Native.one]

theorem last_term (d : ℕ) : Eps.LastB (atTerm d).val.val := by
  rw [Path.exact_term,Eps.LastB,R5Global.Level.RawClean,encoded,height_nil,pile_succ]
  simp [wrap,row,TBMS.Native.Expr.columns,TBMS.Native.one]

theorem first_positive : 0 < R (child (atTerm 0) 0) := by
  obtain ⟨s,x,a,b,g⟩ := Path.first
  have q : x = child (atTerm 0) 0 := Subtype.ext (Subtype.ext b)
  rw [← q,← g];exact R5Global.positive (by rw [a];decide)

theorem term_limit (d : ℕ) : Eps.Limit (termRank d) := by
  rw [← R5TriProbe.at_term];apply limit_of_last (last_term d)
  have a := (Order.one_le_iff_ne_zero.mpr first_positive.ne').trans_lt
    ((R5PointAnchor.increasing (ord_live 0)) (by decide : 0 < 1))
  have l := a.trans (R5PointAnchor.smaller (x:=atTerm 0) (by
    rw [R5PointAnchor.code,Path.exact_term,encoded];simp [wrap]) 1)
  rw [R5TriProbe.at_term] at l ⊢
  exact l.trans_le (R5WEqualityWindow.increasing.monotone (Nat.zero_le _))

theorem positive_limit (d n : ℕ) : Eps.Limit (R (child (atTerm d) (n+1))) := by
  apply limit_of_last
  · rw [Path.raw,List.replicate_succ];exact last_nonempty _ _ _
  have a : 1 ≤ R (child (atTerm d) 0) := by
    cases d with
    | zero => exact Order.one_le_iff_ne_zero.mpr first_positive.ne'
    | succ d => rw [Path.previous,R5TriProbe.at_term];exact (term_limit d).1.le
  exact a.trans_lt ((R5PointAnchor.increasing (ord_live d)) (Nat.succ_pos _))

theorem ordinary_limitE (d n : ℕ) : Eps.Limit (R (ordinary d n)) := by
  cases d <;> exact positive_limit _ _

theorem width_two (d n : ℕ) : (R5PointAnchor.code (child (atTerm d) n)).columns.length = 2 := by
  rw [R5PointAnchor.code,Path.raw,encoded];rfl

theorem step_below (s : MatchStep v x t y) (f : Eps.Limit (R x)) (a : R x < R (ordinary d n)) :
    R y < R (ordinary d n) := by
  refine ((s.value.trans_le (Eps.least (ordinary_limitE _ _) a))).lt_of_ne ?_
  intro h
  have w : (R5PointAnchor.code y).columns.length = 2 := by
    rw [Gate.Anchor.eq_rank h];exact width_two _ _
  have b : 0 < (R5PointAnchor.code x).columns.length := by
    obtain ⟨_,_,k,_⟩ := inner_exists x (zero_lt_one.trans f.1)
    exact k.1.1.positive
  have i := congrArg List.length (ELimit.codeB.mp s.forest)
  rw [w,List.length_append] at i
  change 2 = (R5PointAnchor.code x).columns.length + 2 at i
  omega
end R5ZChain.RankBridge
