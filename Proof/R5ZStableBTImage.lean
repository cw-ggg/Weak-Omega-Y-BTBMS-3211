import R5ZStableBTEntry
import R5ZStableBTJoint

/-! 保留旧名时的单字母形式，以及进入物理变换前的精确像。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZRenameBT (FiniteLeaves)
open R5WReselectReview (Cut)
variable {d y : Forest}

theorem clear_succ (cs : List Column) : ClearPairs (cs.map (Tree.mapCol Nat.succ)) := by
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    cases cs with
    | nil => exact .nil
    | cons c cs =>
      rw [List.map_cons]
      cases g : port c with
      | some p =>
        obtain rfl := port_iff.mp g
        have a : stays (p+1) ∘ Tree.mapCol Nat.succ = stays p := by
          funext c;cases c with
          | nil => rfl
          | cons e es =>
            change decide (p+1 ≤ e.1+1) = decide (p ≤ e.1)
            simp
        refine .skip (p:=p+1) ?_
        rw [List.dropWhile_map,a]
        exact ih _ (by change mass _ < mass _;have := segment_mass p cs;have := rest_lt (bare p) cs;omega)
      | none =>
        refine (clear_keep (mappedPort _ g)).mpr ⟨?_,?_,ih _ (rest_lt _ _)⟩
        · rintro ⟨p,q⟩
          have m : (0,Tree.empty) ∈ Tree.mapCol Nat.succ c := by rw [q];exact .tail _ (.head _)
          simp [treeMapCol_eq_map] at m
        intro e m;rw [treeMapCol_eq_map] at m
        obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
        change ClearPairs (Tree.map Nat.succ x.2).cols
        rw [ker_map_cols];exact ih _ (inner_lt t cs)

theorem stable_encode (a : y = fullHead (dropBase y)) (ne : y ≠ rootBT)
    (no : doubleRoot ∉ y.cols) (g : lift y = encodeHead y) : Stable (encodeHead y) := by
  refine ⟨?_,?_,?_,clear_succ _⟩
  · intro k
    have z := List.map_eq_nil_iff.mp (show y.cols.tail.map (Tree.mapCol Nat.succ) = [] from k)
    apply ne;rw [a,fullHead,dropBase,Tree.cols,z];rfl
  · intro m
    obtain ⟨c,k,q⟩ := List.mem_map.mp (show twice 1 ∈ y.cols.tail.map (Tree.mapCol Nat.succ) from m)
    have e : c = doubleRoot := (pred_col c).symm.trans (congrArg (Tree.mapCol Nat.pred) q)
    exact no (e ▸ List.mem_of_mem_tail k)
  rw [← g];exact capFixed _

theorem raw_iff (u : RealHead d) : Stable d ↔
    leaf (decodeHead d) ∧ doubleRoot ∉ (decodeHead d).cols ∧
    lift (decodeHead d) = d ∧ encodeHead (decodeHead d) = d := by
  constructor
  · intro h
    obtain ⟨a,n,_⟩ := decode_shape u h
    exact ⟨a,n,decode_lift u.1 h,(original_run u.1 h.2.2.2).2.2.1⟩
  rintro ⟨a,n,l,k⟩
  exact k ▸ stable_encode (y:=decodeHead d) rfl a.2 n (l.trans k.symm)

theorem entry_iff (u : RealHead d) (f : FiniteLeaves d) : stable d = true ↔
    ∃ x : Cut, decodeHead d = x.val.val ∧ leaf x.val.val ∧ doubleRoot ∉ x.val.val.cols ∧
      lift x.val.val = d ∧ encodeHead x.val.val = d := by
  rw [stable_iff]
  constructor
  · intro h
    obtain ⟨x,j⟩ := decode_native u h f
    exact ⟨x,j,j ▸ (raw_iff u).mp h⟩
  rintro ⟨x,j,k⟩;rw [raw_iff u,j];exact k

end R5ZStableBT
