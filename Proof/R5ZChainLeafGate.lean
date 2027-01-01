import R5ZChainLeafTerminal

/-! 只留空宿主的第一正支。每个入口内部参数固定，已支付的端点都有实际普通位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (child rho)
open Ordinal
noncomputable section
local notation "B" => R5Series.board
variable {v t : GeneratedExpr} {a b n i k : ℕ} {s : List ℕ}

theorem Drain.out (r : Drain k v a t b) (c : Closed (B v) a) (p : 0 < a)
    (l : a+1 < (B v).n) : rho (child v k) ≤ rho (child t 1) := by
  cases r with
  | stop => omega
  | run _ z f _ _ h =>
    obtain ⟨d,w⟩ := branch_prefix c l k
    obtain ⟨u,q⟩ := h.keep f (p.trans_le z) d
    apply le_trans _ (OmegaY.PTO.child_mono t (by decide : 0 ≤ 1))
    have e : B (child t 0) = (B t).take b := by
      have y := zero_code t.val
      have m := h.data.2.1;rw [R5Series.board,code_n] at m
      rw [m,Nat.add_sub_cancel] at y;exact y
    have y : (B (child v k)).n ≤ b := by rw [h.data.2.1] at u;omega
    dsimp only;rw [← core,← core,e]
    conv => lhs;arg 2;rw [← w,← q]
    rcases y.eq_or_lt with m|m
    · rw [m]
    rw [← take_take _ m.le];exact (wt_take (Nat.zero_le _) (by rw [take_n,h.data.2.1];omega)).le

def gate (n i k : ℕ) := child (terminal n i k) 1

theorem bounds (n i k : ℕ) :
    rho (child (row n (i+1)) k) ≤ rho (gate n i k) ∧ rho (gate n i k) < rho (row n (i+1)) := by
  obtain ⟨b,r⟩ := end_at n i k
  exact ⟨r.out (active _ _).1 (by omega) (active _ _).2,
    (OmegaY.PTO.child_lt _ (nonempty _ (by rw [r.data.2.1];exact Nat.lt_succ_self _)) 1).trans
      (between _ _ _).2⟩

theorem gate_rank (n i : ℕ) : (⨆ k, rho (gate n i k)) = rho (row n (i+1)) := by
  refine le_antisymm (Ordinal.iSup_le fun k => (bounds n i k).2.le) ?_
  apply (OmegaY.PTO.first_cofinal _ (nonempty _ (active n i).2)).2
  rintro _ ⟨k,rfl⟩
  apply Order.succ_le_iff.mpr
  obtain ⟨d,w⟩ := branch_prefix (active n i).1 (active n i).2 k
  have g := wt_take (Nat.zero_le _) d;rw [w,core,core] at g
  exact (g.trans_le (bounds n i (k+1)).1).trans_le (Ordinal.le_iSup _ _)

theorem gate_total (n : ℕ) : (⨆ i, ⨆ k, rho (gate n i k)) = rho (left n) := by
  simp_rw [gate_rank]
  refine le_antisymm (Ordinal.iSup_le fun i => (row_lt n _).le) ?_
  rw [left,← Blocks.cofinal _ _ (by decide)]
  exact Ordinal.iSup_le fun i => ((between n i 0).1.trans (between n i 0).2).le.trans (Ordinal.le_iSup _ i)

theorem carry {W : State} (q : Valid (B v) (a::s)) (l : a+1 < (B v).n)
    (e : Step W (B v,a::s)) : ∃ i u, W.2 = i :: u ∧ col W.1 i = col (B v) a := by
  cases e with
  | erase => omega
  | inside e =>
    cases q;rename_i _ _ c _
    have m := (c.step e).2.1
    refine ⟨_,_,rfl,?_⟩
    apply column_eq;intro j u
    have f := congrArg (fun T : Table => T j u a) m
    simp only [take_bit,Nat.lt_succ_self,true_and] at f;exact iff_of_eq f
  | outside _ p n =>
    cases n with
    | zero => exact ⟨_,_,rfl,by simpa using host p 0⟩
    | succ n => exact ⟨_,_,rfl,host p (n+1)⟩

theorem Drain.trace (r : Drain k v a t b) (q : Valid (B v) (a::s)) :
    ∃ w, Relation.ReflTransGen Step (B t,b::w) (B v,a::s) := by
  induction r generalizing s with
  | stop => exact ⟨_,.refl⟩
  | @run v t a b d l z f _ h _ ih =>
    obtain ⟨u,r⟩ := every q l (k+1)
    obtain ⟨i,u',e,w⟩ := carry q l r
    change u = _ at e;subst u
    have g := (move q r).1
    change col (B (child v (k+1))) i = _ at w
    have e : i = d := by
      cases g;rename_i _ u' y _
      have ud : d < (B (child v (k+1))).n := by cases ‹Drain k (child v (k+1)) d t b› <;> omega
      have o := w.trans h.symm
      rcases lt_trichotomy i d with m|m|m
      · have e : col (B (child v (k+1))) d G i := y.linked m ud
        rw [← o] at e;exact (lt_irrefl _ (Table.lt e)).elim
      · exact m
      have e : col (B (child v (k+1))) i G d := f.linked m u'
      rw [o] at e;exact (lt_irrefl _ (Table.lt e)).elim
    subst i
    obtain ⟨w,p⟩ := ih g;exact ⟨w,p.tail r⟩
end
end R5ZChain.HZY.Segment
