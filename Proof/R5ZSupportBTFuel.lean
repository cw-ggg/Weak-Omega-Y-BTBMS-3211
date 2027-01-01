import R5ZSupportBTTest

/-! 从任意有限可见栈读父，不假定未验证输入的父号单调性。
    可归根时，确定的路径不会重复到达同一号。 -/
set_option maxHeartbeats 1500000
namespace R5ZSupportBT
open BTBMS R5Z.BT
variable {s : Stack} {q : List Key} {p n : ℕ}

theorem returns_step (s : Stack) (q : List Key) (n p : ℕ) : returns s q (n+1) p =
    if p = 0 then true else ((s[p-1]?).bind (fun v => respond p v q)).any (returns s q n) := rfl

theorem returns_more (h : returns s q n p = true) : returns s q (n+1) p = true := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [returns_step] at h ⊢
    split at h
    · next k => rw [if_pos k]
    next k =>
      rw [if_neg k]
      obtain ⟨v,r,t⟩ := any_true.mp h
      exact any_true.mpr ⟨v,r,ih t⟩

theorem returns_mono {k : ℕ} (h : returns s q n p = true) (l : n ≤ k) : returns s q k p = true := by
  induction k,l using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact returns_more ih

theorem Walk.trail (h : Walk 1 s q p) : ∃ l : List ℕ, l.Nodup ∧ (∀ i ∈ l, i < s.length) ∧
    (∀ i ∈ l, returns s q (l.length+1) (1+i) = true) ∧ returns s q (l.length+1) p = true := by
  induction h with
  | done => exact ⟨[],by simp,by simp,by simp,rfl⟩
  | @next i p v g z _ ih =>
    obtain ⟨l,u,w,t,b⟩ := ih
    by_cases m : i ∈ l
    · exact ⟨l,u,w,t,t _ m⟩
    have a : returns s q (l.length+1+1) (1+i) = true := by
      rw [returns_step,if_neg (by omega),Nat.add_sub_cancel_left,g,Option.bind_some,z];exact b
    refine ⟨i::l,List.nodup_cons.mpr ⟨m,u⟩,List.forall_mem_cons.mpr
      ⟨(List.getElem?_eq_some_iff.mp g).1,w⟩,?_,a⟩
    exact List.forall_mem_cons.mpr ⟨a,fun _ e => returns_more (t _ e)⟩

theorem returns_iff (l : s.length < n) : returns s q n p = true ↔ Walk 1 s q p := by
  refine ⟨of_returns,fun t => ?_⟩
  obtain ⟨u,k,r,_,b⟩ := t.trail
  have v : u ⊆ List.range s.length := fun _ m => List.mem_range.mpr (r _ m)
  have z := List.Nodup.length_le_of_subset k v
  rw [List.length_range] at z
  exact returns_mono b (by omega)

theorem pays_iff (m : Mark) : m.pays = true ↔ ∃ e, m.current.getLast? = some e ∧
    Walk 1 m.before (amount (priceRow (m.before.length+1) m.current)) e.1 := by
  rw [Mark.pays,any_true];exact exists_congr (fun _ => and_congr_right fun _ => returns_iff (by omega))
end R5ZSupportBT
