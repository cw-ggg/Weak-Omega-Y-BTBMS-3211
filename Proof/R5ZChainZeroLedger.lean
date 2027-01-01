import R5ZChainZeroPrice

/-! 在叶串支付中保留整个固定前缀，并跟踪前缀以后真实非空列的数目。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZChain.HZY.Zero
open TBMS.Native
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment Segment
noncomputable section
variable {g j a i x n : ℕ} {z y : Cut} {b : Expr} {c : Column} {s : List ℕ} {cs ds : List Column}

def Ledger (j : ℕ) (b : Expr) (n : ℕ) := ∃ cs : List Column,
  b.columns = (Cap.prefixB (j+3)).columns ++ cs ∧ cs.length = n ∧ Column.nil ∉ cs

theorem Ledger.start (j : ℕ) : Ledger j (Cap.prefixB (j+3)) 0 := ⟨[],by simp⟩

theorem Ledger.pop (l : Ledger j (b.snoc c) (n+1)) : Ledger j b n := by
  obtain ⟨ds,r,k,v⟩ := l
  induction ds using List.reverseRecOn with
  | nil => simp at k
  | append_singleton ds d _ =>
    rw [Expr.columns,← List.append_assoc] at r
    rw [List.length_append,List.length_singleton] at k
    exact ⟨ds,List.append_inj_left r (by have z := congrArg List.length r;rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at z;omega),by omega,
      fun h => v (List.mem_append_left _ h)⟩

theorem Ledger.add (l : Ledger j b n) (e : (code z).columns = b.columns ++ cs) (k : cs.length = i)
    (p : ∀ r, r < i → ∃ c, cs[r]? = some c ∧ (chunk (b.columns.length+r) g y).entries <+: c.entries) :
    Ledger j (code z) (n+i) := by
  obtain ⟨ds,r,d,t⟩ := l
  refine ⟨ds ++ cs,by rw [e,r,List.append_assoc],by rw [List.length_append,k,d],?_⟩
  rw [List.mem_append,or_iff_right t]
  intro h
  obtain ⟨m,w,f⟩ := List.mem_iff_getElem.mp h
  obtain ⟨c,a,u⟩ := p m (w.trans_eq k)
  rw [List.getElem?_eq_getElem w,f] at a
  obtain rfl := (Option.some.inj a).symm
  have := u.length_le
  simp [chunk,TBMS.Native.Column.entries] at this

theorem Ledger.push (l : Ledger j b n) (r : (chunk b.columns.length g y).entries <+: c.entries) :
    Ledger j (b.snoc c) (n+1) := by
  obtain ⟨ds,e,d,t⟩ := l
  have p : Column.nil ≠ c := by
    intro h;subst c;have := r.length_le;simp [chunk,TBMS.Native.Column.entries] at this
  exact ⟨ds ++ [c],by rw [Expr.columns,e,List.append_assoc],by simp [d],by simp [t,p]⟩

theorem Ledger.facts (l : Ledger j b n) : Guard b (j+1) ∧ j+1 < b.columns.length ∧
    (Cap.prefixB (j+3)).columns <+: b.columns ∧ ∃ cs, b.columns = Column.nil :: cs ∧ Column.nil ∉ cs := by
  obtain ⟨ds,e,_,t⟩ := l
  refine ⟨?_,by rw [e,List.length_append,Cap.size];omega,⟨ds,e.symm⟩,?_⟩
  · intro i c k r
    rw [e,List.getElem?_append_left (by rw [Cap.size];omega)] at r
    exact Cap.donors _ _ _ r
  obtain ⟨cs,h,u⟩ := Cap.solid (j+3)
  exact ⟨cs ++ ds,by rw [e,h,List.cons_append],by simp [t,u]⟩

theorem count (a x : ℕ) (s : List ℕ) (n : ℕ) : (stack a x s n).length = s.length+(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stack_succ,List.length_cons,ih,add_assoc]
end
end R5ZChain.HZY.Zero
