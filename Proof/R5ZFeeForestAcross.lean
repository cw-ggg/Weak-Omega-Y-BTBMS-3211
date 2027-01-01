import R5ZFeeForestCommon
/-! 证明实际升一窗口中每个晚根的两段和普通尾同时移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {u v m f q d r n i j x y k z : ℕ} {g h : Addr}
local notation "μ" => push q d

theorem move_name (r : ℕ) (l : r ≤ k) : (right q d).name (μ k) (μ r) = (left q d).name k r := by
  rcases lt_or_ge k q with k0|k0
  · simp only [right,left,push_left k0,push_left (l.trans_lt k0),if_pos (show k < q+d by omega)]
  simp only [right,left,push_right k0,if_neg (show ¬ k+d < q+d by omega)];rfl

theorem move_coding (f : k < u) (l : u < i) (t : q ≤ u) (r : ℕ) (z : LocalName u i k r) :
    (right q d).coding (u+d) (i+d) (μ k) (μ r) = (left q d).coding u i k r := by
  have kp := pushMono q d
  have z1 : μ k < u+d := by rw [← push_right t];exact kp f
  have w := move_name (q:=q) (d:=d) k (le_refl k)
  unfold Atlas.coding
  rw [Function.comp_apply,Function.comp_apply]
  rcases z with r0|rfl|r0
  · rw [compact,compact,if_pos (kp.monotone r0),if_pos r0,Atlas.extend,Atlas.extend,
      if_pos (kp.monotone r0),if_pos r0,move_name r r0]
  · rw [push_right t]
    simp only [compact,Atlas.extend,w,if_neg z1.not_ge,if_neg f.not_ge,if_true,
      if_neg (Nat.not_succ_le_self _)];omega
  rw [push_right (t.trans (l.le.trans r0))]
  unfold Atlas.extend compact
  split_ifs <;> omega

variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b

theorem moved_rows (l : q < i) (v : ℕ) : rows B (i+d) (v+d) = run A q d i v := by
  apply List.ext_getElem
  · simp only [run,moveWord,List.length_map,rows_length];omega
  intro j _ _
  simp only [run,moveWord,rows,List.getElem_map,List.getElem_range',one_mul]
  rw [Nat.add_right_comm i d j,every_copy w a b (by omega : q < i+j)]

theorem moved_end (l : q < i) (p : RootRange A (records A i) i j) : endpoint B (i+d) = j+d := by
  have t := p.nonempty
  have s := p.bound
  apply end_at
  refine ⟨rfl,by omega,by omega,?_⟩
  intro x
  by_cases e : i+d < x
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ x)
    rw [below_all w a b (by omega) l.le,p.span];omega
  exact iff_of_false (fun y => e y.left) (fun y => e y.1)

theorem Stem.rewrite (p : Stem A u i j k) (l : q ≤ u) (z : 2 ≤ q) :
    (right q d).read B (i+d) = (left q d).read A i := by
  have e := l.trans_lt p.direct.1.left
  obtain ⟨h,T,r⟩ := p.pair
  have eq : records B (i+d) = entry (u+d) ground :: entry (μ k) (h.map μ) :: T.map (moved q d) := by
    rw [every_copy w a b e,r,List.map_cons,List.map_cons]
    simp only [entry,moved,ofLex_toLex,ground_map (show 0 < q by omega),push_right l]
  rw [p.read,Atlas.read,eq,moved_end w a b e p.block]
  change splitAt (fence ((right q d).name (μ k) (μ k)+2)) ((right q d).tree B (u+d) (i+d) (j+d) (μ k)) = _
  rw [move_name _ le_rfl,Atlas.tree,moved_rows w a b e]
  apply congrArg
  change rename _ (rename (push q d) (rows A i j)) = _
  rw [rename_comp]
  exact p.rename_eq (move_coding p.before p.direct.1.left l)

theorem trial_later (o : A.Ordered) (s : Anchors A) (c : Returns A) (ex : Inactive A) (z : 2 ≤ q) :
    Later A ((left q d).parts A) ((right q d).parts B) q d := by
  intro f m h u v y t i r i0
  have p := c.marked s o ex y.site
  have l := t.trans (y.first o)
  cases k : absName A m v i with
  | none =>
    have e := p.thin o r i0 k
    change weak B (u+d) (i+d) (v+d) = weak A u i v
    rw [weak,moved_rows w a b (l.trans r.1.left),← e.thick s o z l.le,normal_move]
  | some n =>
    obtain ⟨j,l0,e⟩ := find_root o p.block r.1.left i0
    have y := (p.stem r e l0 k).rewrite w a b l.le z
    exact ⟨congrArg (fun t => (ofLex t).1) y,congrArg (fun t => (ofLex t).2) y⟩
end
end R5Z.Fee.Pieces.Forest
