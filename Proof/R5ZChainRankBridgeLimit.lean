import R5ZChainRankBridgeWeight
import R5ZChainRankBridgeChain

/-! 指定强代表的末位给出 ε 极限。应用于九位词、其每个真支和 §17.3 全部小候选。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter R5Global.Layers R5Series.Figure
open OmegaY.PTO (rho)
open R5TriProbe (R)
open scoped Ordinal
variable {d : ℕ} {v : GeneratedExpr} {w : List ℕ}

theorem limit_strong {t : Expr} (u : Strong t) (q : Relative t) (h : rho v = rank t)
    (e : t.val.getLast? ≠ some 4) : Eps.Limit (rho v) := by
  let x := R5WEquality.iso v
  have a : R x = rho v := R5HighIntegrate.rank _ _
  have k : R x = rank t := a.trans h
  have b : 1 < R x := by rw [k];exact above_one u.fixed
  obtain ⟨_,s,m,_⟩ := inner_exists x (zero_lt_one.trans b)
  have f : ω ^ R x = R x := by rw [k];exact u.fixed
  obtain ⟨z,g,y,c,r⟩ := inner_suffix m f
  obtain rfl := unique u.toThin q y.toThin c (k.symm.trans r.symm)
  rw [← a];apply (Eps.limit_iff m b).mp
  refine ⟨(Eps.deep m).mpr (.inr f),fun l => ?_⟩
  have w : 2 < s.val.val.length := (Gate.Zero.lower m.1).1
  exact e (by rw [g,List.getLast?_cons,List.getLast?_drop,if_neg w.not_ge,l];rfl)


theorem closed (e : v.val.val = head d ++ w) (h : ∀ i ∈ w, 4 < i) :
    Eps.Limit (rho v) ∧ ∃ s : Expr, s.val = low d ++ w ∧ Strong s ∧ Relative s ∧ rho v = rank s := by
  obtain ⟨_,s,_,i,u,q,_,f⟩ := factors e (fun _ j => (h _ j).le)
  refine ⟨limit_strong u q f ?_,_,i,u,q,f⟩
  rw [i];intro l
  cases w with
  | nil =>
    have a := last_gap d
    change some (Vlast d) = some 4 at l
    have := Option.some.inj l;omega
  | cons x xs =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at l
    obtain ⟨z,b⟩ := List.getLast?_eq_some_iff.mp l
    exact (lt_irrefl 4) (h 4 (by rw [b];simp))

theorem native_closed (d : ℕ) : Eps.Limit (rho (native d)) ∧ ∃ s : Expr,
    s.val = [1,2,d+5,d+5+H d,Vlast d,Vlast d+d+4] ∧ Strong s ∧ Relative s ∧ rho (native d) = rank s := by
  have := last_gap d
  exact closed (v:=native d) (d:=d) (w:=[Vlast d+d+4]) rfl (by simp;omega)

theorem branch_tail (d n : ℕ) : ∃ w, sequence d n = head d ++ w ∧ ∀ i ∈ w, 4 < i := by
  induction n with
  | zero =>
    refine ⟨[],?_,by simp⟩
    simp [sequence,head,triple,List.range_succ]
  | succ n ih =>
    obtain ⟨w,e,h⟩ := ih
    refine ⟨w ++ triple d (n+1),by rw [append_triple,e,List.append_assoc],?_⟩
    have := last_gap d
    rw [List.forall_mem_append];exact ⟨h,by simp [triple];omega⟩

theorem branch_closed (d n : ℕ) : Eps.Limit (rho (branch d n)) := by
  obtain ⟨w,e,h⟩ := branch_tail d n
  exact (closed ((formula d n).trans e) h).1

theorem small_closed (n : ℕ) : Eps.Limit (rho (smallNode n)) := by
  obtain ⟨w,e,h⟩ := branch_tail 0 n
  have y : (smallNode n).val.val = head 0 ++ (w ++ [endVal 0 n + 2,5,8,10]) := by
    rw [small_eq,candidate,Small.tailWord,bridgeWord,e,List.append_assoc,List.append_assoc];rfl
  apply (closed y _).1
  rw [List.forall_mem_append];exact ⟨h,by have := last_gap 0;simp [endVal];omega⟩
end R5ZChain.RankBridge
