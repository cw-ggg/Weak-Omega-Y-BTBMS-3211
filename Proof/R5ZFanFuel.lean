import R5ZFanBlocks

/-! 外列数给出的可执行燃料。即使对数保长，下一次取出的每个分量都更短。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global
open R5Series.Figure.Gate.Fall (powerB power_cols)
open R5ZCheck.Outer (components lower reset reset_cons chunks split_cons)
open BTBMS (Forest Tree)
open Ordinal
open scoped Ordinal
variable {x a v : Cut} {f t : Forest}

private theorem chunk_lengths (xs : List BTBMS.Column) :
    (R5ZCheck.Outer.split [] xs).1.length ≤ xs.length ∧
    ∀ cs ∈ (R5ZCheck.Outer.split [] xs).2, cs.length < xs.length := by
  induction xs with
  | nil => exact ⟨le_rfl,fun _ m => nomatch m⟩
  | cons c xs ih =>
    rw [split_cons,List.length_cons]
    split
    · refine ⟨Nat.zero_le _,?_⟩
      intro cs m
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.lt_succ_of_le ih.1
      exact Nat.lt_succ_of_lt (ih.2 _ m)
    exact ⟨Nat.succ_le_succ ih.1,fun _ m => Nat.lt_succ_of_lt (ih.2 _ m)⟩

private theorem reset_length {n : ℕ} {xs : List (List BTBMS.Column)}
    (h : ∀ cs ∈ xs, cs.length ≤ n) (m : f ∈ reset xs) : f.cols.length ≤ n := by
  induction xs generalizing f with
  | nil => exact (List.not_mem_nil m).elim
  | cons cs xs ih =>
    rw [reset_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact h _ (.head _)
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp m
    have k := ih (fun _ e => h _ (.tail _ e)) g
    cases u
    rw [lower,Tree.map,Tree.cols,BTBMS.Scan.treeMapCols_eq_map,List.length_map];exact k

theorem component_width (m : f ∈ components t) : f.cols.length ≤ t.cols.length := by
  apply reset_length _ m
  intro cs h
  obtain ⟨l,k,rfl⟩ := List.mem_map.mp h
  exact (chunk_lengths t.cols).2 l k

theorem width_pos (p : 0 < R x) : 0 < x.val.val.cols.length := by
  obtain ⟨_,e⟩ := start p
  rw [e];simp

theorem First.width (h : First a v x) : x.val.val.cols.length = a.val.val.cols.length + v.val.val.cols.length := by
  rw [h.raw,plus_cols]

theorem First.short (h : First a v x) : v.val.val.cols.length < x.val.val.cols.length := by
  rw [h.width];exact Nat.lt_add_of_pos_left (width_pos (Ordinary.positive h.clean))

theorem Split.width (h : Split a v x) : x.val.val.cols.length = a.val.val.cols.length + v.val.val.cols.length := by
  rw [← h.raw];exact power_cols ([],a.val.val) ([],v.val.val)

theorem log_components (c : Ordinary.Clean x) (n : logB x.val.val ≠ x.val.val) :
    ∃ a v : Cut, Split a v x ∧ (components (logB x.val.val) = components v.val.val ∨
      (0 < R v ∧ components (logB x.val.val) = a.val.val :: components v.val.val)) := by
  obtain ⟨a,v,h⟩ := split c
  refine ⟨a,v,h,?_⟩
  simp only [logB,h.scan]
  split
  · exact .inl rfl
  next d =>
    have pos : 0 < R v := by
      by_contra! t
      have q := h.rank
      rw [le_antisymm t zero_le,opow_zero,mul_one] at q
      have z := ((strong a).mp h.base).resolve_left (fun e => d (unit.mpr e))
      exact n ((log_leaf c).mpr ((leaf_iff _).mpr (by rw [q];exact z)))
    obtain ⟨b,u,p⟩ := first pos
    rw [p.head,prepend]
    split
    · right
      rw [← p.head,combine,List.foldr_cons,← combine,combine_components,components_plus h.base.1]
      exact ⟨pos,rfl⟩
    left;rw [← p.head,combine_components]

theorem log_width (c : Ordinary.Clean x) (n : logB x.val.val ≠ x.val.val)
    (m : f ∈ components (logB x.val.val)) : f.cols.length < x.val.val.cols.length := by
  obtain ⟨a,v,h,g⟩ := log_components c n
  have l := width_pos (Ordinary.positive h.base.1)
  rw [h.width]
  have k : f ∈ components v.val.val → f.cols.length < a.val.val.cols.length + v.val.val.cols.length :=
    fun e => (component_width e).trans_lt (Nat.lt_add_of_pos_left l)
  rcases g with r|⟨d,r⟩
  · rw [r] at m;exact k m
  rw [r] at m
  rcases List.mem_cons.mp m with rfl|u
  · exact Nat.lt_add_of_pos_right (width_pos d)
  exact k u
end R5ZFan
