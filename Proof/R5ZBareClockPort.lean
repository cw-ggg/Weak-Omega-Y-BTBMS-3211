import R5ZBareClockScale
/-! 在 OneY/PairPTO/Port 的截尾和补充储备中同时保留上层证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native OneY.RootGeometry
variable {s B n m : Nat} {D : Scores} {f : Nat → Nat} {t : ZeroY.Expr}

theorem shrink (a : Live s B n D f t) (top : Top n D f t) (hm : m < n) :
    ∃ u, ExpansionPath t u ∧ StrictDescent u t ∧ Port s B m D f u ∧ Top m D f u := by
  have bound := a.inside hm
  obtain ⟨u, path, len, pre, par, diff⟩ :=
    sponsor t (by omega : f m + 1 < t.values.length) (a.follower hm) (a.height hm)
  have stop : u.values.length - 1 = f m + 1 := by omega
  have prev : u.values.length - 2 = f m := by omega
  have strict := path.eq_or_strictDescent.resolve_left (by rintro rfl;omega)
  refine ⟨u, path, strict, ⟨⟨?_, ?_, ?_, ?_, ?_, fun lt hi => a.separated lt (Nat.lt_trans hi hm)⟩,
    by omega, by rw [stop, prev]; exact par, by rw [stop, prev]; exact diff, ?_⟩,Top.keep top hm.le pre ?_⟩
  · refine a.scale.trim (Nat.le_of_lt hm)
      (fun lt hi => a.scale.increasing lt (Nat.lt_trans hi hm)) ?_
    intro k i j _ _ hj
    have := a.separated hj hm
    exact (score_agrees pre (by omega : f j < f m+1) k).symm
  · intro i hi
    have := a.separated hi hm
    omega
  · intro i hi
    have := a.separated hi hm
    rw [← pre.2 (f i+1) (by omega)]
    exact a.follower (Nat.lt_trans hi hm)
  · intro i hi
    have := a.separated hi hm
    rw [← pre.height (by omega : f i+1 < f m+1)]
    exact a.height (Nat.lt_trans hi hm)
  · intro i hi
    rw [stop]
    have sep := a.separated hi hm
    have li := a.active (Nat.lt_trans hi hm)
    have lm := (ParentForest.Ancestor.direct (F := (word t).row.forest)
      (a.follower hm)).trans (a.active hm)
    have anc := ParentForest.ancestor_of_zeroY (F := (word t).row.forest)
      (ZeroY.Forest.ancestor_of_common_target (word t).row.forest.parent_left
        (ParentForest.ancestor_to_zeroY li) (ParentForest.ancestor_to_zeroY lm) sep)
    exact .step (ParentForest.ancestor_prefix_forward _ _ _ pre.2 anc (Nat.lt_succ_self _)) par
  · intro i hi
    rw [prev]
    exact a.separated hi hm

  · intro i l
    exact (a.scale.increasing l hm).trans (Nat.lt_succ_self _)

private theorem descent_after {a b d : ZeroY.Expr} (step : Step b a)
    (path : ExpansionPath b d) : StrictDescent d a := by
  rcases path.eq_or_strictDescent with rfl | down
  · exact .single step
  · exact Relation.TransGen.trans down (.single step)

private theorem keep_bottom (a : ZeroY.Expr) {z : RootAddress}
    (root : findBadRoot a.values a.legal (a.values.length - 1) = some z)
    (N L : Nat) (len : L ≤ (expand a N).values.length) :
    let bad := (findBadRoot_sound _ _ _ root).2
    ∀ v, v < L → ((expandedMountain (word a) bad 0).row 0).parent v =
      (word ((expand a N).take L)).row.forest.parent v := by
  have pre : (word (expand a N)).row.AgreesBelow (word ((expand a N).take L)).row L :=
    word_agrees (fun _ h => (List.getElem?_take_of_lt h).symm)
  intro bad v hv
  have same := expandValues_parent_of_badRoot _ _ N root 0 0 (Nat.lt_of_lt_of_le hv len)
  exact same.symm.trans (pre.2 _ hv)

private theorem connect_tail {g : Nat → Nat} {F : ParentForest} {l a : Nat}
    (h : F.Ancestor a (g 0)) (links : ∀ {i}, i < l → F.Ancestor (g i) (g (i+1))) :
    F.Ancestor a (g l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    exact (ih (fun lt => links (Nat.lt_succ_of_lt lt))).trans (links (Nat.lt_succ_self l))

/-- Choose an arbitrary finite amount of fuel *after* the port was
fixed. The reserve columns are the old last column and its successive
copies. The end word is a genuine strict descendant of the port. -/
theorem supply (a : Port s B n D f t) (top : Top n D f t) (l : Nat) :
    ∃ u, StrictDescent u t ∧ Fuel s B n D f u l ∧ Top n D f u := by
  obtain ⟨z, root, above⟩ := a.bad
  let x := t.values.length - 1
  let L := x - z.column
  let g := fun i => x + i * L
  let b := expand t (l + 1)
  let u := b.take (g l + 1)
  have bad : BadAt (word t) z.layer z.row x z.column :=
    (findBadRoot_sound _ _ _ root).2
  have zx : z.column < x := (rows (layers (word t) z.layer).row z.row).forest.parent_left bad.1
  have width : b.values.length = x + (l+1) * L := by
    change (expandValues t.values t.legal (l+1)).length = _
    rw [expandValues_of_badRoot _ _ _ root, reconstructedValues_length]
  have spacious : g l + 1 ≤ b.values.length := by
    unfold g
    rw [width, Nat.succ_mul]
    have hl : 0 < L := Nat.sub_pos_of_lt zx
    omega
  have len : u.values.length = g l + 1 := List.length_take.trans (Nat.min_eq_left spacious)
  have endEq : g l = u.values.length - 1 := by omega
  have inside : x ≤ g l := Nat.le_add_right _ _
  have pre : (word t).row.AgreesBelow (word u).row x := by
    apply word_agrees
    intro i hi
    change t.values[i]? = ((expandValues t.values t.legal (l+1)).take (g l + 1))[i]?
    rw [List.getElem?_take_of_lt (by omega : i < g l + 1)]
    exact (expandValues_prefix _ _ _ hi).symm
  have kept : ∀ v, v < g l + 1 →
      ((expandedMountain (word t) bad 0).row 0).parent v =
        (word u).row.forest.parent v := keep_bottom t root _ _ spacious
  have chain : ∀ {i}, i < l → (word u).row.forest.Ancestor (g i) (g (i+1)) := by
    intro i hi
    have path : (word t).row.forest.Ancestor z.column x :=
      active_parent_layer_ancestor _ bad.1 (Nat.zero_le _)
    have step := expand_bottom_shift bad above path (Nat.le_refl _) (Nat.le_refl _) (i+1)
    have eq : z.column + (i+1) * (x-z.column) = g i := by
      unfold g L
      rw [Nat.succ_mul]
      omega
    rw [eq] at step
    have le : g (i+1) ≤ g l := Nat.add_le_add_left (Nat.mul_le_mul_right L hi) x
    exact ParentForest.ancestor_prefix_forward _ _ _ kept step (Nat.lt_succ_of_le le)
  have start : ∀ {i}, i < n → (word u).row.forest.Ancestor (f i + 1) (g 0) := by
    intro i hi
    have eq : ∀ v, v < x + 1 → (word t).row.forest.parent v =
        (word u).row.forest.parent v := by
      intro v hv
      exact (expand_bottom_prefix bad above v (by omega)).symm.trans (kept v (by omega))
    have g0 : g 0 = x := by simp [g]
    rw [g0]
    exact ParentForest.ancestor_prefix_forward _ _ _ eq (a.active hi) (Nat.lt_succ_self _)
  have step : Step b t := step_iff_nonempty.mpr ⟨by
    intro h
    have := a.positive
    simp [h] at this, l + 1, rfl⟩
  refine ⟨u, descent_after step (path_take _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, a.separated⟩,
    ⟨g, endEq, fun hi => (start hi).lt, chain⟩⟩,Top.keep top le_rfl pre ?_⟩
  · apply a.scale.transport a.scale.increasing
    intro k i j _ _ hj
    exact (score_agrees pre (Nat.lt_trans (Nat.lt_succ_self _) (a.inside hj)) k).symm
  · intro i hi
    rw [← endEq]
    exact Nat.lt_of_lt_of_le (a.inside hi) inside
  · intro i hi
    rw [← pre.2 _ (a.inside hi)]
    exact a.follower hi
  · intro i hi
    rw [← pre.height (a.inside hi)]
    exact a.height hi
  · intro i hi
    rw [← endEq]
    exact connect_tail (start hi) chain

  · intro i hi
    exact Nat.lt_trans (Nat.lt_succ_self _) (a.inside hi)
end R5ZBareClock
