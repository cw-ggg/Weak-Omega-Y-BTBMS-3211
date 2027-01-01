import R5ZChainRankBridgeChain

/-! 第二支上方的原生等秩族。每一轮同时给出母项、全部孩子及其严格区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.RankBridge
open R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5WEqualityWindow (atTerm)
open R5PointAnchor (child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Translator (EqualRank)
noncomputable section

def baseX := child (atTerm 0) 1

def pair (k : ℕ) : Data := Nat.rec (motive:=fun _ => Data)
  ([1,3,4,2,5,8,10],baseX.val.val) (fun _ p => ELimit.peak p) k

theorem pair_succ (k : ℕ) : pair (k+1) = ELimit.peak (pair k) := rfl

theorem pair_word (k : ℕ) : (pair k).1 = [1,3,4,2,5,8,10] ++ (List.replicate k [4,5]).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (pair k).1 ++ [4,5] = _
    rw [ih,List.replicate_succ',List.flatten_append,List.append_assoc];rfl

theorem two (k : ℕ) : 2 ∈ (pair k).1 := by rw [pair_word];exact List.mem_append_left _ (by decide)

theorem levels (k : ℕ) : ∃ v x, pair k = raw v x ∧ rho v = R x ∧ Eps.Limit (R x) ∧
    R baseX ≤ R x ∧ R x < R (ordinary 0 0) := by
  induction k with
  | zero =>
    obtain ⟨v,x,a,b,g⟩ := Path.second
    have h : x = baseX := Subtype.ext (Subtype.ext b)
    subst x
    exact ⟨_,_,Prod.ext a.symm rfl,g,positive_limit 0 0,le_rfl,
      R5PointAnchor.increasing (ord_live 0) (by decide : 1 < 2)⟩
  | succ k ih =>
    obtain ⟨v,x,h,g,f,l,u⟩ := ih
    have m := two k;rw [h] at m
    obtain ⟨t,y,s⟩ := extend (v:=v) m g f
    refine ⟨_,_,?_,s.equal,s.fixed,l.trans ?_,step_below s f u⟩
    · rw [pair_succ,h];exact Prod.ext s.weak.symm s.forest.symm
    rw [s.value];exact (Eps.strict (R x) 0).le

theorem level (k : ℕ) : EqualRank (pair k).1 (pair k).2 := by
  obtain ⟨v,x,h,g,_⟩ := levels k
  rw [h];exact ⟨v,x,rfl,rfl,g⟩

theorem family (k : ℕ) : ∃ v x t y, pair k = raw v x ∧ pair (k+1) = raw t y ∧
    MatchStep v x t y ∧ rho v = R x ∧ R baseX ≤ R x ∧
    R y < R (ordinary 0 0) ∧ (∀ d n, R y < rho (branch d n)) ∧
    ∀ n, R x < R (child y n) ∧ R (child y n) < R y := by
  obtain ⟨v,x,h,g,f,l,u⟩ := levels k
  have m := two k;rw [h] at m
  obtain ⟨t,y,s⟩ := extend (v:=v) m g f
  have a : pair (k+1) = raw t y := by rw [pair_succ,h];exact Prod.ext s.weak.symm s.forest.symm
  refine ⟨v,x,t,y,h,a,s,g,l,step_below s f u,?_,?_⟩
  · intro d n
    have e : t.val.val = (pair (k+1)).1 := (congrArg Prod.fst a).symm
    rw [← s.equal,compare,e,pair_word,formula]
    cases d with
    | zero => exact List.Lex.cons (List.Lex.cons (List.Lex.rel (show 4 < H 0 by decide)))
    | succ d => exact List.Lex.cons (List.Lex.rel (by omega : 3 < d+1+3))
  intro n
  rw [(s.ranks n).2,s.value]
  refine ⟨?_,Eps.strict _ _⟩
  induction n with
  | zero => exact OneY.PairPTO.epsilonAbove_lt _
  | succ n ih => exact ih.trans (OneY.PairPTO.epsilonAbove_lt _)
end
end R5ZChain.RankBridge
