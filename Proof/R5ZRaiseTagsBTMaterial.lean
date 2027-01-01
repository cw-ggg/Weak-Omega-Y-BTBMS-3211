import R5ZRaiseTagsBTPrefix
set_option maxHeartbeats 2400000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZBTMaterial hiding pair
open R5ZBTFirst (labels Last LC LL labels_cons labels_app labels_ne LC_eq LL_app LL_cons LC_cons
  gword_append prefix_col prefix_slot)
open R5WReselectReview (Cut)
variable {n p r : ℕ} {d F G : Forest} {cs ds bs ts : List Column} {c a : Column}
  {x y : Cut} {s : Stack}
open R5ZBTFirst (endAt)

theorem primary_names (u : Supplied d) : scan 1 (primary d).cols.tail ⊆ names d := by
  obtain ⟨p,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨_,_,_,v⟩ := R5ZPaste.supplied_iff.mp (R5ZBTFirst.clipped p h (endAt d)).1
  have a := R5ZBTMaterial.proper_tail (R5ZBTFirst.clipped p h (endAt d)).1.1 v
  have t : Proper (.node (R5ZBTFirst.kept d).cols) := a
  have k := down_scan (cs:=(R5ZBTFirst.kept d).cols) 1 (fun _ m => ⟨t.outer m,fun _ j => t.inner m j⟩)
  change scan 1 ((R5ZBTFirst.kept d).map (·-1)).cols ⊆ _
  rw [ker_map_cols,show (fun x : ℕ => x-1) = Nat.pred from rfl,k]
  obtain ⟨cs,e⟩ := p.start
  have z := R5ZTreeBT.whole_context d
  have i : Context d [R5ZSupportBT.whole doubleRoot] d.cols.tail := by
    rw [e] at z;rw [e,List.tail_cons];exact Context.tail (ds:=[doubleRoot]) z
  have j : names d = scan 2 d.cols.tail := by rw [names_eq e,e,List.tail_cons]
  rw [j];exact scan_clip h i (proper_tail p h) (by rw [R5ZPaste.node_cols];exact clipped _)

theorem support_names (u : Supplied d) (e : R5ZSupportBT.support d = x.val.val)
    (l : lift x.val.val ≤ d) : scan 1 x.val.val.cols.tail ⊆ names d := by
  have s : Strong x.val.val := e ▸ u.strong
  have h := primary_lower ((strong_raw _).mp s).1 u.1 l
  have k := (best_primary u.1).trans_lt (material_lt u)
  rw [e,adjoin,← R5ZPaste.node_cols (primary d),board_lt] at k
  rw [← R5ZPaste.node_cols x.val.val,← R5ZPaste.node_cols (primary d),board_le] at h
  obtain ⟨ds,j,b⟩ := board_interval h k
  have ex : Exit 1 ds := by
    cases ds with
    | nil => intro _ t;contradiction
    | cons c ds =>
      obtain ⟨bs,r⟩ := (u.1.shifted (x.val.val.cols.length-1)).start
      rw [r] at b
      have w : tokens c ≤ tokens doubleRoot := (List.cons_lt_cons_iff.mp b).elim le_of_lt (fun y => y.1.le)
      intro i r
      rcases shortest w with rfl|rfl|rfl
      · contradiction
      · exact (Option.some.inj r) ▸ Nat.zero_lt_succ _
      exact (Option.some.inj r) ▸ Nat.zero_lt_succ _
  have hi : ∀ q, bare q ∈ x.val.val.cols.tail → 1 ≤ q := by
    intro q m;cases q with
    | zero => exact (s.2 (List.mem_of_mem_tail m)).elim
    | succ => omega
  have pos := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1)
  have q := primary_names u
  rw [j,List.tail_append_of_ne_nil (List.length_pos_iff.mp pos),R5ZTreeSB.scan_append hi ex] at q
  exact fun _ m => q (List.mem_append_left _ m)
end R5ZRaiseTagsBT
