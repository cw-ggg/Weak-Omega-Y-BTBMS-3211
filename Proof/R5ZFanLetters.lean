import R5ZFanCapOrder

/-! 双裸块串与高帽的实际插入规则。这里只证明字母形状、非增及切分，不假定帽的最小许可。 -/
set_option maxHeartbeats 1450000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan R5Z.Phys
variable {x a : Cut} {d : Forest} {cs : List Column}

def DoubleBlock (d : Forest) := isDouble d = true ∧ ∀ c ∈ d.cols.tail, stays 1 c = true

def letters (f : Forest) : List Forest :=
  if 1 < cut f then prepend (lift (high f)) (doubles f) else doubles f

private theorem finish_member {α : Type} {f g : α → α} {a : α} {xs : List α}
    (m : a ∈ finish f g xs) : ∃ b ∈ xs, f b = a ∨ g b = a := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨b,r,k⟩ := List.mem_map.mp m
    exact ⟨b,(List.dropLast_prefix xs).subset r,.inl k⟩
  obtain ⟨b,r,k⟩ := List.mem_map.mp m
  exact ⟨b,List.mem_of_mem_getLast? (Option.mem_toList.mp r),.inr k⟩

private theorem shifted_stays {c : Column} (h : c ≠ []) : stays 1 (Tree.mapCol Nat.succ c) = true := by
  cases c with
  | nil => contradiction
  | cons a => exact decide_eq_true (Nat.succ_pos a.1)

private theorem end_stays {c : Column} (h : c ≠ []) : stays 1 (capCol capBT c) = true := by
  cases c with
  | nil => contradiction
  | cons a c =>
    by_cases k : c = []
    · subst c
      rw [show [a] = [] ++ [a] from rfl,cap_col,tip,if_neg (by simp [Keep])]
      exact decide_eq_true (Nat.succ_pos a.1)
    rw [capCol,finish_cons _ _ _ _ k]
    exact decide_eq_true (Nat.succ_pos a.1)

theorem lift_block (c : Clean x) : DoubleBlock (lift x.val.val) := by
  obtain ⟨cs,e,n⟩ := clean_cols c
  refine ⟨by simp [isDouble,lift,Tree.cols],?_⟩
  rw [lift,Tree.cols,List.tail_cons,cap_eq,step,Tree.cols,e,List.tail_cons,Tree.cols]
  intro u m
  obtain ⟨b,w,k⟩ := finish_member m
  have g : b ≠ [] := fun t => n (t ▸ w)
  rcases k with rfl|rfl
  · exact shifted_stays g
  exact end_stays g

private theorem seg_mem {cs : List Column} {t : Column} (u : t ∈ segment 1 cs) : stays 1 t = true := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [segment,List.takeWhile_cons] at u
    split at u
    · next k => rcases List.mem_cons.mp u with rfl|u;exact k;exact ih u
    contradiction

theorem doubles_block (c : Clean x) (h : d ∈ doubles x.val.val) : DoubleBlock d := by
  obtain ⟨m,l⟩ := List.mem_filter.mp h
  obtain ⟨i,g,rfl⟩ := member c m
  obtain ⟨b,e,_⟩ := g
  refine ⟨l,?_⟩
  rw [block,trim,normal_cons e,Tree.cols]
  change ∀ t ∈ segment 1 _, stays 1 t = true
  intro t u
  exact seg_mem u

theorem prepend_mem {f d : Forest} {xs : List Forest} (m : d ∈ prepend f xs) :
    d = f ∨ d ∈ xs := by
  cases xs with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons a xs =>
    rw [prepend] at m;split at m
    · exact List.mem_cons.mp m
    exact .inr m

theorem letters_block (s : Strong x.val.val) (m : d ∈ letters x.val.val) : DoubleBlock d := by
  have c := ((strong_raw _).mp s).1
  obtain ⟨a,e,k,_⟩ := high_spec s
  rw [letters] at m
  split at m
  · rcases prepend_mem m with rfl|m
    · rw [e];exact lift_block ((strong_raw _).mp k).1
    exact doubles_block c m
  exact doubles_block c m

theorem ordered_prepend (f : Forest) {xs : List Forest} (h : xs.Pairwise (fun a b => b ≤ a)) :
    (prepend f xs).Pairwise (fun a b => b ≤ a) := by
  cases xs with
  | nil => simp [prepend]
  | cons a xs =>
    rw [prepend];split
    · next k =>
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      exact List.forall_mem_cons.mpr ⟨k,fun b t => ((List.pairwise_cons.mp h).1 b t).trans k⟩
    exact h

theorem letters_order (c : Clean x) : (letters x.val.val).Pairwise (fun a b => b ≤ a) := by
  rw [letters];split
  · exact ordered_prepend _ (sorted c)
  exact sorted c

theorem letters_nonempty (h : leaf x.val.val) : letters x.val.val ≠ [] := by
  intro z
  rw [letters] at z
  split at z
  · generalize doubles x.val.val = ds at z
    cases ds with
    | nil => contradiction
    | cons => rw [prepend] at z;split at z <;> contradiction
  next t =>
    have b := cut_pos ((strong_raw _).mp h.1).1
    have g := rebuild h.1
    rw [z,show ∀ i, emit i [] = [] from fun _ => rfl,List.append_nil] at g
    apply h.2
    obtain ⟨cs,e,_⟩ := clean_cols ((strong_raw _).mp h.1).1
    have u : (high x.val.val).cols = [[]] := by
      rw [high,Tree.cols,show cut x.val.val = 1 by omega,e];rfl
    rw [u] at g
    exact g.symm

theorem lift_width (f : Forest) (p : 0 < f.cols.length) : (lift f).cols.length = f.cols.length := by
  have t := congrArg (fun d : Forest => d.cols.length) (unlift f)
  rw [Tree.map,Tree.cols,treeMapCols_eq_map,List.length_map,List.length_tail,Tree.cols,List.length_tail] at t
  have g : 0 < (lift f).cols.length := by rw [lift,Tree.cols,List.length_cons];omega
  omega

theorem letters_width (s : Strong x.val.val) (m : d ∈ letters x.val.val) :
    d.cols.length ≤ x.val.val.cols.length := by
  rw [letters] at m;split at m
  · next h =>
    rcases prepend_mem m with rfl|m
    · rw [lift_width _ (by rw [cut_len];omega),cut_len]
      exact List.idxOf_le_length
    exact (letter_width s m).le
  exact (letter_width s m).le
end R5ZFan
