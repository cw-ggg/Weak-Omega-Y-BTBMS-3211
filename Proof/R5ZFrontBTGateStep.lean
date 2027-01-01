import R5ZFrontBTGateLocal

/-! 截到第一双裸以前，改末裸，加帽，最后剥去根低片。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTGate
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZRaisedBT
open R5ZZoneBTRun hiding cut
open R5ZStableBT (decodeHead encodeHead stable_iff)
open R5ZTreeBT (head book tree)
open R5WReselectReview (Cut)
variable {H d f y : Forest} {n : ℕ} {x : Cut}

theorem Shape.nonempty (s : Shape H) : (decodeHead H).cols.tail ≠ [] := by
  have h := (stable_iff.mp s.literal).1
  exact fun e => h (List.map_eq_nil_iff.mp (show H.cols.tail.map (Tree.mapCol Nat.pred) = [] from e))

theorem Shape.tall (s : Shape H) : ∀ c ∈ (decodeHead H).cols.tail, R5ZFan.tall c = true := by
  intro c m
  have k : Tree.mapCol Nat.succ c ∈ H.cols.tail := by
    rw [←(original s).2.2]
    exact List.mem_map_of_mem (f:=Tree.mapCol Nat.succ) m
  rw [R5ZFan.tall,decide_eq_true_eq]
  by_contra! z
  rcases shortest z with rfl|rfl|rfl
  · have t := s.clean.1.2 _ k;contradiction
  · have t := s.clean.2 _ (List.mem_of_mem_tail k);contradiction
  exact (stable_iff.mp s.literal).2.1 k

theorem Shape.strong (s : Shape H) : Strong (decodeHead H) := by
  refine ⟨⟨by rw [R4Validity.columns];rfl,?_⟩,?_⟩
  · rw [R4Validity.columns,decodeHead,Tree.cols,List.map_cons,List.tail_cons]
    intro h;obtain ⟨c,m,e⟩ := List.mem_map.mp h
    have t := s.tall c m
    obtain rfl := (R4Validity.col_nil _).mp e
    contradiction
  intro m
  have k := (List.mem_cons.mp m).resolve_left (by decide)
  have t := s.tall _ k
  contradiction

theorem compare (r : Raised (table n f) f y) (s : Shape H) (h : supportLeaves H ⊆ old n) :
    f < H ↔ y < decodeHead H := by
  have k := (compare_all (price_order r.order) r.align start_link (local_trace s h r.order.high)).lt
  rw [R5ZTreeBT.tails_lt r.block.1 s.clean.1,k]
  conv_rhs => rw [r.start,fullHead,decodeHead,board_lt,dropBase,Tree.cols]
  simp [board,decodeHead,Tree.cols]

theorem high_ge (s : Shape H) (a : Strong x.val.val) (h : decodeHead H ≤ x.val.val) :
    decodeHead H ≤ high x.val.val ∧ 1 < cut x.val.val := by
  have t := List.takeWhile_append_of_pos (l₂:=[]) s.tall
  simp only [List.append_nil,List.takeWhile_nil] at t
  have l : decodeHead H ≤ high x.val.val := by
    have e := (R5ZRaiseImageBT.regular_tail a).1
    have b : board (decodeHead H).cols.tail ≤ board x.val.val.cols.tail := by
      conv_rhs at h => rw [←R5ZPaste.node_cols x.val.val,e]
      rw [decodeHead,board_le] at h
      exact ((cons_cases h).resolve_left (lt_irrefl _)).2
    have v := tall_mono b
    rw [t] at v
    rw [high_tall a,decodeHead,board_le]
    exact List.cons_le_cons _ v
  refine ⟨l,(high_trivial a).mp ?_⟩
  intro e
  rw [e] at l
  have m : rootBT < decodeHead H := by
    rw [rootBT,decodeHead,board_lt]
    apply List.Lex.cons
    obtain ⟨c,cs,k⟩ := List.exists_cons_of_ne_nil s.nonempty
    change board [] < board (decodeHead H).cols.tail
    rw [k];exact List.Lex.nil
  exact l.not_gt m

theorem cap_ge (s : Shape H) (a : Strong x.val.val) (h : decodeHead H ≤ x.val.val) :
    H ≤ lift (high x.val.val) := by
  have k := (original s).2.2
  have e : lift (decodeHead H) = H :=
    (R5ZStableBT.lift_same (y:=decodeHead H) (by rw [k];exact stable_iff.mp s.literal)).trans k
  rcases (high_ge s a h).1.eq_or_lt with l|l
  · rw [←l,e]
  have start : (high x.val.val).cols.head? = some [] := by rw [high_tall a];rfl
  exact e.ge.trans (lift_strict (x:=decodeHead H) rfl start l).le

theorem strip (v : Supplied d) (s : Shape H) (h : head d < H) : d < H := by
  have r := R5ZTreeBT.data v
  have a := r.shape.blocks
  rw [r.back] at a
  have t := R5ZTreeBT.head_lt (R5ZTreeBT.clean_head v.1) s.clean a
    (u:=plain .empty) ⟨.inl rfl,by simp [plain]⟩ h
  rw [r.join] at t
  cases H
  simpa [R5ZTreeBT.join,plain,put_nil,R5ZBTMaterial.paintAll,R5ZPaste.node_cols,Tree.empty,Tree.cols] using t

def first (ds : List Forest) := ds.head?.map head

theorem first_ge (s : Shape H) (a : Strong x.val.val) (h : decodeHead H ≤ x.val.val) :
    ∃ v, first (scanLetters x.val.val) = some v ∧ H ≤ v := by
  obtain ⟨d,ds,e,l⟩ := first_cap (high_ge s a h).2
  have p := supplied a (d:=d) (by rw [e];exact .head _)
  rw [scan_letters ((strong_raw _).mp a).1,e]
  exact ⟨head d,rfl,le_of_not_gt (mt (strip p s) ((cap_ge s a h).trans l).not_gt)⟩

theorem first_lt (a : RealHead f) (r : Raised (table n f) f y)
    (s : Shape H) (u : supportLeaves H ⊆ old n) (p : ∀ x ∈ first (scanLetters y), x < H) : f < H := by
  obtain ⟨⟨v,rfl⟩,k,_⟩ := R5ZRaiseNativeBT.native r a
  apply (compare r s u).mpr
  by_contra! l
  obtain ⟨z,e,g⟩ := first_ge s k l
  exact g.not_gt (p _ e)
end R5ZFrontBTGate
