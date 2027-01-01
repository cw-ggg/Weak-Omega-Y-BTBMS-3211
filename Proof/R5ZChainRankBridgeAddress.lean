import R5ZChainRankBridgeLimit

/-! 旧局部窗口内的无秩比较判据。存在性来自普通侧的上界，判断只检查弱词数字。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5WEqualityWindow (atTerm)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open R5Translator (EqualRank)
variable {d : ℕ} {s v : GeneratedExpr} {x : Cut} {w : List ℕ}

theorem window (l : 0 < R x) (h : R x < R5Global.Level.root d) :
    ∃! s : GeneratedExpr, Beyond.Inner d (raw s x) := by
  have b := h.trans (Eps.ltJ _)
  obtain ⟨s,p,_⟩ := Gate.represent l (b.trans (Higher.aboveJ _))
  refine ⟨s,(Beyond.inner p).mpr b,fun t q => ?_⟩
  obtain ⟨a,i,_⟩ := Gate.Zero.slice q.1
  exact Gate.Zero.identified a p.1 i

theorem term_window (d : ℕ) : ∃! s : GeneratedExpr, Beyond.Inner d (raw s (atTerm d)) := by
  apply window <;> rw [R5TriProbe.at_term]
  · exact zero_lt_one.trans (term_limit _).1
  exact (anchors d).2

theorem branch_window (d n : ℕ) : ∃! s : GeneratedExpr, Beyond.Inner d (raw s (ordinary d n)) :=
  window (zero_lt_one.trans (ordinary_limitE d n).1) ((ord_below d n).trans (anchors d).2)

theorem digits_iff (a : Beyond.Inner d (raw s x)) (b : Eps.Limit (R x))
    (e : v.val.val = head d ++ w) (h : ∀ i ∈ w, 4 < i) :
    EqualRank (head d ++ w) x.val.val ↔ s.val.val = [1,d+4] ++ ((low d ++ w).tail) := by
  obtain ⟨t,i,u,p,r⟩ := (closed e h).2
  obtain ⟨z,g,y,c,q⟩ := inner_suffix a b.2.1
  have f : s.val.val.take 2 = [1,d+4] := (Gate.Zero.lower a.1).2.2.1
  constructor
  · rintro ⟨v',x',a',b',h'⟩
    obtain rfl : v' = v := Subtype.ext (Subtype.ext (a'.trans e.symm))
    obtain rfl : x' = x := Subtype.ext (Subtype.ext b')
    obtain rfl := unique u.toThin p y.toThin c (r.symm.trans (h'.trans q.symm))
    rw [← i,g,List.tail_cons,← f,List.take_append_drop]
  intro j
  have k : z = t := by
    apply Subtype.ext
    rw [g,j,i];rfl
  exact ⟨v,x,e,rfl,r.trans (k ▸ q)⟩

theorem term_digits (a : Beyond.Inner d (raw s (atTerm d))) :
    EqualRank (word d) (atTerm d).val.val ↔
      s.val.val = [1,d+4,2,d+5,d+5+H d,Vlast d,Vlast d+d+4] := by
  have f : Eps.Limit (R (atTerm d)) := by rw [R5TriProbe.at_term];exact term_limit _
  exact digits_iff (w:=[Vlast d+d+4]) (v:=native d) a f rfl (by have := last_gap d;simp;omega)

theorem zero_digits (a : Beyond.Inner 0 (raw s (atTerm 0))) :
    EqualRank [1,3,8,9,2,5,13,21,25] (atTerm 0).val.val ↔
      s.val.val = [1,4,2,5,13,21,25] := term_digits a

theorem small_digits (n : ℕ) (a : Beyond.Inner 0 (raw s (ordinary 0 n))) :
    EqualRank (candidate 0 n) (ordinary 0 n).val.val ↔
      s.val.val = [1,4] ++ (candidate 0 n).drop 4 := by
  obtain ⟨w,e,h⟩ := branch_tail 0 n
  have y : candidate 0 n = head 0 ++ (w ++ [endVal 0 n + 2,5,8,10]) := by
    rw [candidate,Small.tailWord,bridgeWord,e,List.append_assoc,List.append_assoc];rfl
  rw [y]
  apply digits_iff (v:=smallNode n) a (ordinary_limitE _ _) ((small_eq n).trans y)
  rw [List.forall_mem_append];exact ⟨h,by have := last_gap 0;simp [endVal];omega⟩
end R5ZChain.RankBridge
