import R5ZEvenTerm

namespace R5ZEvenTerm
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open LiftRun (yRun bRun)
open LiftRun.Even (input letter cost)
open R5ZEvenBT (table)
open R5ZFullTerm (needY needB bound)
open R5ZTipStruct (Ext)
open R5ZSelfTerm.Checks (single)
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

theorem retains : Ext R5ZSelfTerm.decideY decideY ∧ Ext R5ZSelfTerm.decideBT decideBT := by
  constructor
  · intro x y h
    obtain ⟨n,e⟩ := R5ZSelfTerm.decideY_graph.mp h
    exact decideY_graph.mpr ⟨n,(LiftRun.Even.extension n).1 _ _ e⟩
  intro y x h
  obtain ⟨t,n,e⟩ := R5ZSelfTerm.decideBT_graph.mp h
  exact decideBT_graph.mpr ⟨t,n,(LiftRun.Even.extension n).2.1 _ _ e⟩

theorem family (k : ℕ) : decideY (input k) = some (table k) ∧ decideBT (table k) = some (input k) ∧
    R5ZSelfTerm.decideY (input k) = none ∧ R5ZSelfTerm.decideBT (table k) = none := by
  obtain ⟨f,g⟩ := LiftRun.Even.both k 0
  exact ⟨decideY_graph.mpr ⟨2,f⟩,decideBT_graph.mpr ⟨R5ZEvenBT.native k,2,g⟩,
    R5ZSelfTerm.decideY_reject.mpr (LiftRun.Even.oldY_missing k),
    R5ZSelfTerm.decideBT_reject.mpr (.inr (LiftRun.Even.oldB_missing k))⟩

theorem requestY (k : ℕ) : needY (input k) = [letter k] := by
  have h := (LiftRun.Even.all k).native
  rw [needY,if_pos (valid (family k).1)]
  apply single (A:=Site.ySite) (d:=letter k) Codec.words_ok h.fixed h.blocks h.support h.tree
  · exact Site.weak_source.height_le (R5ZYFirst.native_iff.mpr h.fin.1.1)
  apply Heads.weak_model.law.identity _ h.fin.1
  change ∀ t ∈ weak.support (letter k), _
  rw [h.support];simp

theorem requestB (k : ℕ) : needB (table k) = [R5ZEvenBT.head k] := by
  have h := LiftRun.Even.target k
  apply single (A:=Site.bSite) (d:=R5ZEvenBT.head k) Codec.forests_ok h.fixed h.blocks h.support h.tree
  · exact Site.ordinary_source.height_le h.real.1
  apply Heads.ordinary_model.law.identity _ h.real
  change ∀ t ∈ ordinary.support (R5ZEvenBT.head k), _
  rw [h.support];simp

theorem costs (k : ℕ) : budgetY (input k) = cost k ∧ budgetB (table k) = cost k := by
  have s : yRun.stable (letter k) = true := (LiftRun.Even.all k).native.stable
  have t : bRun.stable (R5ZEvenBT.head k) = true := (LiftRun.Even.target k).stable
  simp only [budgetY,budgetB,requestY,requestB,bound,List.map_cons,List.map_nil,
    List.foldl_cons,List.foldl_nil,Nat.zero_max,depthY,depthB,depth,s,t,if_true,
    (LiftRun.Even.requests k).1,(LiftRun.Even.requests k).2,List.length_replicate,and_self]

/-- 首遍候选读出后恰好只需复查同族弱头，故两遍取最大值不增加预算。 -/
theorem budgets (k : ℕ) : budgetY (input k) = cost k ∧ budgetB (table k) = cost k ∧
    recheck (table k) = [letter k] ∧ budgetBT (table k) = cost k ∧ rawBudget (table k) = cost k := by
  have a := R5ZEvenBT.native k
  have c := ((recheck_iff a).mp (family k).2.1).1
  have e : recheck (table k) = needY (input k) := by rw [recheck,again,c];rfl
  obtain ⟨f,g⟩ := costs k
  have b : budgetBT (table k) = cost k := by
    rw [budgetBT,e,g,←budgetY,f,max_self]
  exact ⟨f,g,e.trans (requestY k),b,by rw [rawBudget,if_pos (R5ZPaste.check_iff.mpr a),b]⟩

theorem probes (k n : ℕ) :
    probeY n (input k) = (if cost k ≤ n then some (some (table k)) else none) ∧
    checkedBT n (table k) = (if cost k ≤ n then some (some (input k)) else none) := by
  obtain ⟨f,_,_,_,g⟩ := budgets k
  split
  · next h => rw [word_done (f.le.trans h),raw_done (g.le.trans h),(family k).1,(family k).2.1];exact ⟨rfl,rfl⟩
  next h =>
    have s : yRun.stable (letter k) = true := (LiftRun.Even.all k).native.stable
    have t : bRun.stable (R5ZEvenBT.head k) = true := (LiftRun.Even.target k).stable
    rw [probeY_short,checkedBT_short,and_iff_right (R5ZEvenBT.native k)]
    constructor
    · rw [Bool.eq_false_iff,Ne,readyY,requestY,List.all_eq_true,List.forall_mem_singleton,
        exactY s,(LiftRun.Even.requests k).1,List.length_replicate]
      exact h
    rw [Bool.eq_false_iff,Ne,readyBT,Bool.and_eq_true,readyB,requestB,List.all_eq_true,
      List.forall_mem_singleton,exactB t,(LiftRun.Even.requests k).2,List.length_replicate]
    exact fun u => h u.1
end R5ZEvenTerm
