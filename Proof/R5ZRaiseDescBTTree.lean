import R5ZRaiseDescBTCount
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

theorem putSize (u : Blocks w) (l : p < r) (m : e ∈ w.kids) :
    2 + size e ≤ vis (putLayer r p w) := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil => contradiction
  | cons a es ih =>
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp u.2
    rw [put_cons,List.cons_append,pairSize,add_above (R5ZTreeBT.high_shift l ha)
      (R5ZTreeBT.put_exit (w:=⟨es,v⟩) u.1 _ _),ker_shift_node,Tree.cols,mapSize (ker_shiftVal_strictMono _ _)]
    rcases List.mem_cons.mp m with rfl|k
    · unfold size;omega
    have z := ih (r:=r+a.cols.length) (by omega) ⟨u.1,hs⟩ k
    omega

theorem splitSize (u : Supplied d) : size d = size (head d) + vis (low d) := by
  have a := R5ZTreeBT.block_head u.1
  have l : ∀ j, bare j ∈ (head d).cols.tail → 2 ≤ j := by
    intro j m
    have z : 1 ≤ j := of_decide_eq_true (a.2 _ m)
    have t := of_decide_eq_true (R5ZTreeBT.head_keep (d:=d) (List.mem_of_mem_tail m))
    exact z.lt_of_ne fun e => t.1 (by rw [e])
  have ex : Exit 2 (low d) := by
    intro j z
    cases k : low d with
    | nil => rw [k] at z;contradiction
    | cons a cs =>
      rw [k] at z
      rcases trigger_iff.mp (R5ZTreeBT.low_start k) with rfl|⟨_,rfl⟩ <;>
        obtain rfl := Option.some.inj z <;> decide
  rw [size,← R5ZTreeBT.split d,List.tail_append_of_ne_nil
    (List.length_pos_iff.mp (R5ZTreeBT.pos a)),add l ex];rfl

theorem low_eq (u : Supplied d) : low d = putLayer ((head d).cols.length+1) 1 (layer d) := by
  have a := congrArg Tree.cols (R5ZTreeBT.root_read u).1
  rw [R5ZTreeBT.join,Tree.cols,← R5ZTreeBT.split d,List.append_cancel_left_eq] at a
  exact a.symm

theorem treeSize (u : Supplied d) (m : h ∈ Named.heads (tree d)) :
    size h < size d ∨ h = d := by
  induction d using (measure mu).wf.induction with
  | h d ih =>
    rw [R5ZTreeBT.tree_eq u.1] at m
    have z := splitSize u
    rcases List.mem_cons.mp m with rfl|m
    · by_cases k : low d = []
      · have t := R5ZTreeBT.split d;rw [k,List.append_nil] at t
        right;exact (R5ZPaste.node_cols _).symm.trans ((congrArg Tree.node t).trans (R5ZPaste.node_cols _))
      have := pos k;left;omega
    change h ∈ Named.heads (packet (layer d)) ++ [] at m;rw [List.append_nil] at m
    have kids (e) (k : e ∈ (layer d).kids) := ((R5ZTreeBT.children u).2.2 e k).1
    obtain ⟨e,k,a⟩ := owner kids m
    have b : Blocks (layer d) := ⟨R5ZTreeBT.root_base u,fun j m => (kids j m).1⟩
    have v := putSize b (Nat.succ_lt_succ (R5ZTreeBT.pos (R5ZTreeBT.block_head u.1))) k
    rw [low_eq u] at z
    change 2 + size e ≤ vis (putLayer ((head d).cols.length+1) 1 (layer d)) at v
    left;rcases ih _ (child_mass k u.1) (kids e k) a with f|rfl <;> omega

end R5ZRaiseDescBT
