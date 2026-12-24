import R5WBranchesSupport

/-! The root column and all descendant columns, with the first bare
slot removed only at the root. A listed stack may lie in a deeper height. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WHistory R5WPool OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z j p q : N}

def Mentions (x y r j p : N) :=
  let t := add R r j
  let c := get R y j
  p < t ∧ ∃ b s n k, Listed R x b s ∧ b ≤ n ∧ n < len R s ∧
  (∀ i ≤ j, get R s (add R r i) = get R y i) ∧ Parent R (get R s n) k p ∧
  ((n = t ∧ (R.zero < k ∨ R.right (get R c R.zero) ≠ R.zero)) ∨
    (t < n ∧ Above R s n t))

theorem mentions_support (arr : Arrays R x) (a : Inspect R x) (s : Readable R x)
    (r : Root R x z) (d : Direct R z j)
    (h : Mentions R x (word R z) (base R z) j p) :
    p = number R (loc R z) := by
  obtain ⟨lt,b,u,n,k,l,lo,hi,g,f,e⟩ := h
  obtain ⟨q,w⟩ := a.laws s l hi lo f.1
  obtain rfl := first_eq R f w.parent
  have old : R5WHistory.Old R u n (add R (base R z) j) p := by
    rcases e with ⟨rfl,keep⟩|⟨v,ab⟩
    · exact w.root (by rw [g _ le_rfl];exact keep)
    exact w.support _ v ab lt
  obtain ⟨v,_,edge,path⟩ := old
  rw [rep_iff,g _ le_rfl] at edge
  rcases direct_reply R arr a s r d with ⟨_,bad⟩|⟨_,reply⟩
  · exact (bad v edge).elim
  have same : v = number R (loc R z) := by
    rcases edge with ⟨e,h⟩|⟨e,h⟩ <;> rcases reply with ⟨f,q⟩|⟨f,q⟩
    · exact first_eq R h q
    · contradiction
    · contradiction
    exact first_eq R h q
  subst v
  apply halt R _ path
  intro q
  rw [rep_iff,show get R u (number R (loc R z)) = _ from g _ d.1.le]
  exact none_of_closed R arr r.bound r.closed q

theorem mentions_live (r : Root R x z) (d : Direct R z j)
    (h : Reply R (get R (word R z) j) (number R (loc R z))) :
    Mentions R x (word R z) (base R z) j (number R (loc R z)) := by
  obtain ⟨u,ls,l,_,g⟩ := r.listed
  let t := add R (base R z) j
  have upper : t < len R u := by rw [l];exact shift_strict R _ d.2.1
  obtain ⟨k,parent,keep⟩ : ∃ k, Parent R (get R (word R z) j) k (number R (loc R z)) ∧
      (R.zero < k ∨ R.right (get R (get R (word R z) j) R.zero) ≠ R.zero) := by
    rcases h with ⟨_,e⟩|⟨n,e⟩
    · exact ⟨R.one,e,.inl ((lt_next R).mpr le_rfl)⟩
    exact ⟨R.zero,e,.inr n⟩
  exact ⟨shift_strict R _ d.1,_,u,t,k,ls,base_le R _ _,upper,
    fun _ l => g _ (l.trans_lt d.2.1),by rw [show get R u t = _ from g _ d.2.1];exact parent,
    .inl ⟨rfl,keep⟩⟩
end
end R5WBranches
