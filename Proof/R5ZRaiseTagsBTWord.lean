import R5ZRaiseTagsBTCap
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {d e h x y : Forest} {w : Layer}
open R5WReselectReview (Cut)
variable {a : Cut} {xs : List Forest}

theorem emit_names (u : Word xs) (i : ℕ) (l : 0 < i) :
    scan i (emit i xs) = xs.flatMap names := by
  induction xs generalizing i with
  | nil => rfl
  | cons d xs ih =>
    obtain ⟨g,t⟩ := u.cons
    obtain ⟨cs,k⟩ := g.start
    have j : ∀ c ∈ (shift 1 (i-1) d).cols, c = doubleRoot ∨ stays 1 c = true := by
      obtain ⟨bs,f⟩ := (g.shifted (i-1)).start
      have hi := (g.shifted (i-1)).2;rw [f,List.tail_cons] at hi
      rw [f];exact List.forall_mem_cons.mpr ⟨.inl rfl,fun c m => .inr (hi c m)⟩
    rw [emit_cons,R5ZTreeSB.scan_append (fun q h => of_decide_eq_true
      ((j _ h).resolve_left (by simp [bare,doubleRoot,lowRoot]))) (R5ZRaiseDescBT.emitExit t _),
      shift,ker_map_cols,List.length_map,ih t _ (by omega),List.flatMap_cons,k,names_eq k,
      List.map_cons,double_shift,unfold_scan]
    have eq := R5ZTreeSB.scan_shift (i-1) 2 cs
    rw [show 2+(i-1) = i+1 by omega] at eq
    exact congrArg (· ++ _) eq

theorem split_word (u : Strong a.val.val) :
    scan 1 a.val.val.cols.tail = scan 1 (R5ZFan.high a.val.val).cols.tail ++
      (doubles a.val.val).flatMap names := by
  have v := ((strong_raw _).mp u).1
  have len : 0 < (R5ZFan.high a.val.val).cols.length := (cut_len _).symm ▸ cut_pos v
  have l : ∀ j, bare j ∈ (R5ZFan.high a.val.val).cols.tail → 1 ≤ j := by
    intro j m;cases j with
    | zero =>
      obtain ⟨x,g,h,_⟩ := high_spec u
      rw [g] at m;exact (h.2 (List.mem_of_mem_tail m)).elim
    | succ => omega
  have w : Word (doubles a.val.val) := fun _ m => doubles_block v m
  have t := congrArg Tree.cols (rebuild u)
  conv_lhs => rw [← t,Tree.cols,List.tail_append_of_ne_nil (List.length_pos_iff.mp len),
    R5ZTreeSB.scan_append l (R5ZRaiseDescBT.emitExit w _),List.length_tail,
    show 1+((R5ZFan.high a.val.val).cols.length-1) = (R5ZFan.high a.val.val).cols.length by omega,emit_names w _ len]

theorem letter_names (u : Strong a.val.val) (k : e ∈ scanLetters a.val.val) (p : Supplied e) :
    names e ⊆ scan 1 a.val.val.cols.tail := by
  rw [scan_letters ((strong_raw _).mp u).1,letters] at k
  rw [split_word u]
  intro x m
  have go (j : e ∈ doubles a.val.val) : x ∈ scan 1 (R5ZFan.high a.val.val).cols.tail ++ (doubles a.val.val).flatMap names := List.mem_append_right (scan 1 (R5ZFan.high a.val.val).cols.tail)
    (List.mem_flatMap.mpr ⟨_,j,m⟩)
  split at k
  · rcases prepend_mem k with rfl|k
    · rw [cap p] at m;exact List.mem_append_left _ m
    exact go k
  exact go k
end R5ZRaiseTagsBT
