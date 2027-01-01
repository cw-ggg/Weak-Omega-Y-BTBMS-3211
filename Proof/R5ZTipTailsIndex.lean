import R5ZTipStructBridge
import R5ZCantorHeadNative

/-! 同一份有限字典允许下标缺口。对实际叶逐一取下标，绝不改用位置。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZTipStruct (fresh fresh_le fresh_eq TailCode changeValue)
variable {α β γ : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
  {xs : List α} {ys : List β}

/-- 两次改名和一次合成改名完全相同，连失败和预算也相同。 -/
theorem run_comp (f : α → Option β) (g : β → Option γ) (a : Form α) (n : ℕ) :
    (run f n a).bind (run g n) = run (fun x => (f x).bind g) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | zero => rfl
    | atom x => simp only [next,visit]; cases f x <;> rfl
    | more u v =>
      rw [next,next (fun x => (f x).bind g),visit,visit,← ih,← ih]
      cases run f n u <;> cases run f n v <;> simp [next,visit]

theorem change_comp (f : α → Option β) (g : β → Option γ) (s : Sized α) :
    (changeNames f s).bind (changeNames g) = changeNames (fun x => (f x).bind g) s := by
  unfold changeNames
  have h := run_comp f g s.term s.budget
  split <;> rename_i e <;> rw [e] at h
  · split <;> simp_all
  · simp only [Option.bind_some] at h ⊢
    split <;> rename_i b <;> rw [b] at h <;> split <;> simp_all

/-- 原始输入也成立。正确取回原值另需有限叶条件。 -/
theorem change_eq (C : Codec α) (D : Codec β) (x : α) :
    changeValue (E := Small.Label) ⟨C.labels,C.build⟩ ⟨D.labels,D.build⟩ x = C.changeSmall D x := by
  change (changeNames C.index (C.read x)).bind (Option.map D.write ∘ changeNames (some ∘ D.tag)) = _
  rw [← Option.map_bind (f := changeNames (some ∘ D.tag)) (g := D.write),change_comp]
  have e : (fun x => (C.index x).bind (some ∘ D.tag)) = C.moveSmall D := by
    funext z; unfold Codec.moveSmall; cases C.index z <;> rfl
  rw [e]; rfl

theorem indexed (p : C.Correct N) (h : Tagged C xs) :
    xs.mapM C.index = some (xs.filterMap C.index) ∧ xs = (xs.filterMap C.index).map C.tag := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨e,r⟩ := ih fun _ m => h _ (.tail _ m)
    simp only [List.mapM_cons,List.filterMap_cons,p.index,e,List.map_cons]
    exact ⟨rfl,congrArg (C.tag i :: ·) r⟩

theorem index_mem (p : C.Correct N) (h : Tagged C xs) (i : ℕ) :
    i ∈ xs.filterMap C.index ↔ C.tag i ∈ xs := by
  conv_rhs => rw [(indexed p h).2]
  exact (List.mem_map_of_injective p.tag_inj).symm

theorem index_sorted [LinearOrder α] (p : C.Ready N) (h : Tagged C xs)
    (o : xs.Pairwise (· < ·)) : (xs.filterMap C.index).Pairwise (· < ·) := by
  rw [(indexed p.toCorrect h).2,List.pairwise_map] at o
  exact o.imp (fun k => p.tag_order.lt_iff_lt.mp k)

theorem width (p : C.Correct N) (h : Tagged C xs) :
    C.width xs = some (fresh (xs.filterMap C.index)) := by
  rw [Codec.width,(indexed p h).1,Option.map_some]
  apply congrArg some
  apply le_antisymm
  · rw [Codec.maximum_le]
    exact ⟨Nat.zero_le _,fresh_le.mp le_rfl⟩
  · exact fresh_le.mpr ((Codec.maximum_le _ _ _).mp le_rfl).2

theorem move_list (p : C.Correct N) (D : Codec β) (h : Tagged C xs) :
    xs.mapM (C.moveSmall D) = some ((xs.filterMap C.index).map D.tag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := h _ List.mem_cons_self
    rw [List.mapM_cons,p.move_tag,ih (fun _ m => h _ (.tail _ m)),List.filterMap_cons,p.index]
    rfl

theorem move_indices (p : C.Correct N) (q : D.Correct M) (h : Tagged C xs)
    (e : xs.mapM (C.moveSmall D) = some ys) :
    Tagged D ys ∧ ys.mapM (D.moveSmall C) = some xs ∧
    xs.filterMap C.index = ys.filterMap D.index ∧ C.width xs = D.width ys := by
  have k : Tagged D ys := by
    rw [Option.some.inj (e.symm.trans (move_list p D h))]
    intro y m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨i,rfl⟩
  have r := Option.some.inj ((move_list p D h).symm.trans e)
  have t := (indexed q k).2
  have same := List.map_injective_iff.mpr q.tag_inj (r.trans t)
  exact ⟨k,by rw [move_list q C k,← same,← (indexed p h).2],same,by rw [width p h,width q k,same]⟩

theorem move_iff [LinearOrder α] [LinearOrder β] (p : C.Ready N) (q : D.Ready M)
    (h : Tagged C xs) (k : Tagged D ys) (o : xs.Pairwise (· < ·)) (r : ys.Pairwise (· < ·)) :
    xs.mapM (C.moveSmall D) = some ys ↔ (∀ i, C.tag i ∈ xs ↔ D.tag i ∈ ys) := by
  simp only [← index_mem p.toCorrect h,← index_mem q.toCorrect k]
  constructor
  · intro e i; rw [(move_indices p.toCorrect q.toCorrect h e).2.2.1]
  intro m
  rw [move_list p.toCorrect D h,(index_sorted p h o).eq_of_mem_iff (index_sorted q k r) m,
    ← (indexed q.toCorrect k).2]

end R5ZTipTails
