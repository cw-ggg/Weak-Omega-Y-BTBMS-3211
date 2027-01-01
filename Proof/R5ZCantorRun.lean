import R5ZCantorWrite
/-! The executable change of alphabet is defined exactly when all its leaves have images. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {f : α → Option β} {n : ℕ} {a : Form α} {b : Form β}

theorem depth_map (h : run f n a = some b) : depth a = depth b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    cases a with
    | zero => obtain rfl := (Option.some.inj h).symm; rfl
    | atom => obtain ⟨y,_,rfl⟩ := leaf.mp h; rfl
    | more e t =>
      obtain ⟨u,v,l,m,rfl⟩ := run_more.mp h
      exact congrArg₂ (fun x y : ℕ => max x y + 1) (ih l) (ih m)

theorem enough (h : run f n a = some b) {k : ℕ} (d : depth a ≤ k) : run f k a = some b := by
  induction n generalizing k a b with
  | zero => contradiction
  | succ n ih =>
    cases a with
    | zero =>
      obtain rfl := (Option.some.inj h).symm
      cases k with
      | zero => exact (Nat.not_succ_le_zero 0 d).elim
      | succ => rfl
    | atom =>
      obtain ⟨y,m,rfl⟩ := leaf.mp h
      cases k with
      | zero => exact (Nat.not_succ_le_zero 0 d).elim
      | succ => exact leaf.mpr ⟨y,m,rfl⟩
    | more e t =>
      obtain ⟨u,v,l,m,rfl⟩ := run_more.mp h
      change max (depth e) (depth t) + 1 ≤ k at d
      cases k with
      | zero => omega
      | succ k => exact run_more.mpr ⟨u,v,ih l (by omega),ih m (by omega),rfl⟩

def changeNames (f : α → Option β) (s : Sized α) : Option (Sized β) :=
  match h : run f s.budget s.term with
  | none => none
  | some y => some ⟨y,s.budget,(depth_map h).symm.trans_le s.bound⟩

theorem change_iff {s : Sized α} : (∃ t, changeNames f s = some t ∧ t.term = b) ↔
    run f s.budget s.term = some b := by
  unfold changeNames
  split <;> rename_i eq <;> simp [eq]

theorem accepts {s : Sized α} : (∃ t, changeNames f s = some t) ↔
    ∀ x ∈ leaves s.term, ∃ y, f x = some y := by
  have j := (domain (f:=f) (n:=s.budget) (a:=s.term)).trans (and_iff_right s.bound)
  exact Iff.trans (by unfold changeNames;split <;> rename_i eq <;> simp [eq]) j

theorem change_inverse {g : β → Option α} (inv : ∀ x y, f x = some y ↔ g y = some x)
    (s : Sized α) (t : Sized β) :
    (∃ u, changeNames f s = some u ∧ u.term = t.term) ↔
    ∃ u, changeNames g t = some u ∧ u.term = s.term := by
  rw [change_iff,change_iff]
  exact ⟨fun h => enough (inverse inv h) t.bound,
    fun h => enough (inverse (fun x y => (inv y x).symm) h) s.bound⟩

theorem supported {r : α → Ordinal.{0}} (h : Normal r a) :
    ∀ x ∈ leaves a, ω ^ r x = r x ∧ r x ≤ val r a := by
  induction h with
  | empty => exact fun _ m => (List.not_mem_nil m).elim
  | leaf w =>
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨w,le_rfl⟩
  | @add e t h j k l ie it =>
    intro x m
    have q := (Normal.add h j k l).smaller
    rcases List.mem_append.mp m with p|p
    · exact ⟨(ie x p).1,(ie x p).2.trans q.1.le⟩
    · exact ⟨(it x p).1,(it x p).2.trans q.2.le⟩

theorem normal_smaller {r : α → Ordinal.{0}} (h : Normal r a) (ne : ∀ x, a ≠ atom x) :
    ∀ x ∈ leaves a, r x < val r a := by
  cases h with
  | empty => exact fun _ m => (List.not_mem_nil m).elim
  | leaf => exact (ne _ rfl).elim
  | add h j k l =>
    intro x m
    have q := (Normal.add h j k l).smaller
    exact (List.mem_append.mp m).elim (fun p => (supported h x p).2.trans_lt q.1)
      (fun p => (supported j x p).2.trans_lt q.2)

end R5Z.Cantor
