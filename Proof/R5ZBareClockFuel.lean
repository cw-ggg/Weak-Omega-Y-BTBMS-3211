import R5ZBareClockScale
/-! 改写 OneY/PairPTO/FuelStep 的底层接缝和储备列论证。
    接缝只需层号或行号为正，截断时另保留上层的实分数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
variable {s B n l c u x k j y z p q : Nat} {D : Scores} {f : Nat → Nat}
    {t t' v : ZeroY.Expr}

private theorem expanded_length
    (root : findBadRoot t'.values t'.legal (t'.values.length-1) = some ⟨k,j,c⟩) :
    (expand t' 1).values.length = (t'.values.length-1) + (t'.values.length-1-c) := by
  change (expandValues t'.values t'.legal 1).length = _
  rw [expandValues_of_badRoot _ _ _ root,reconstructedValues_length,Nat.one_mul]

private theorem expand_bottom_parent
    (root : findBadRoot t'.values t'.legal (t'.values.length-1) = some ⟨k,j,c⟩)
    (lt : y < (expand t' 1).values.length) :
    (word (expand t' 1)).row.forest.parent y =
      ((expandedMountain (rootedSequence t'.values t'.legal) (findBadRoot_sound _ _ _ root).2 0).row 0).parent y :=
  expandValues_parent_of_badRoot _ _ 1 root 0 0 lt

private theorem expand_bottom_height
    (root : findBadRoot t'.values t'.legal (t'.values.length-1) = some ⟨k,j,c⟩)
    (lt : y < (expand t' 1).values.length) :
    height (word (expand t' 1)).row y =
      (expandedMountain (rootedSequence t'.values t'.legal) (findBadRoot_sound _ _ _ root).2 0).height y :=
  expandValues_height_of_badRoot _ _ 1 root 0 lt

private theorem old_eq (W : CopyCoordinates.Context) :
    W.parentCopy 1 = Price.old W.y W.x := by
  funext x
  simp only [CopyCoordinates.Context.parentCopy,Price.old,CopyCoordinates.Context.length,Nat.one_mul]

theorem above_bottom (len : t'.values.length = x+1)
    (pay : Payment (word t) (word t') u x k j c)
    (root : findBadRoot t'.values t'.legal x = some ⟨k,j,c⟩)
    (hcu : c < u) (hux : u < x) (pos : 0 < k ∨ 0 < j) :
    Bottom (word t) (word (expand t' 1)) c u x := by
  have e : x = t'.values.length-1 := by omega
  subst x
  have span := expanded_length root
  have pre := pay.pre
  refine ⟨hcu,hux,?_,?_,?_,?_,?_⟩
  · intro y hy
    rw [expand_bottom_parent root (by omega : y < (expand t' 1).values.length),
      expandedMountain_parent_original _ _ _ _ hy]
    exact pre.2 _ hy
  · intro y hy
    rw [expand_bottom_height root (by omega : y < (expand t' 1).values.length),
      expandedMountain_height_original _ _ _ hy]
    exact pre.height hy
  · rw [expand_bottom_parent root (by omega : t'.values.length-1 < (expand t' 1).values.length)]
    by_cases hk : 0 < k
    · rw [expandedMountain,dif_pos hk]
      exact ((pay.tip 0 hk).parents 0).trans
        ((badAtLowerContext _ pay.bad hk).parent_original (r := 0) (Nat.le_refl _)).symm
    · have eq : k = 0 := by omega
      subst k
      simp only [expandedMountain,Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact (pay.below 0 (pos.resolve_left hk)).trans
        ((badAtTerminalContext _ pay.bad).parent_low_original (pos.resolve_left hk) (Nat.le_refl _)).symm
  · intro y hcy hy
    rw [expand_bottom_parent root (by omega :
      y+(t'.values.length-1-c) < (expand t' 1).values.length),pre.2 _ hy]
    by_cases hk : 0 < k
    · rw [expandedMountain,dif_pos hk]
      let L := badAtLowerContext _ pay.bad hk
      have h := L.parent_zero_parentCopy hcy (Nat.le_of_lt hy) 1
      rw [L.coordinates.parentCopy_bad 1 (Nat.le_of_lt hcy),Nat.one_mul,old_eq] at h
      exact h
    · have eq : k = 0 := by omega
      subst k
      simp only [expandedMountain,Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      let P := badAtTerminalContext _ pay.bad
      have h := P.parent_parentCopy_nonroot hy (Nat.ne_of_gt hcy) 1 0
      rw [P.coordinates.parentCopy_bad 1 (Nat.le_of_lt hcy),Nat.one_mul,old_eq] at h
      exact h
  · intro y hcy hy
    rw [expand_bottom_height root (by omega :
      y+(t'.values.length-1-c) < (expand t' 1).values.length),pre.height hy]
    by_cases hk : 0 < k
    · rw [expandedMountain,dif_pos hk]
      let L := badAtLowerContext _ pay.bad hk
      have h := L.height_parentCopy_ge (Nat.le_of_lt hy) 1
      rw [L.coordinates.parentCopy_bad 1 hcy,Nat.one_mul] at h
      exact h
    · have eq : k = 0 := by omega
      subst k
      simp only [expandedMountain,Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      let P := badAtTerminalContext _ pay.bad
      have h := P.height_parentCopy hy 1
      rw [P.coordinates.parentCopy_bad 1 hcy,Nat.one_mul] at h
      exact Nat.le_of_eq h.symm

/-- The selected old suffix is unchanged as a graph at row zero. -/
private theorem before_last {F : ParentForest} (hp : F.Ancestor p x)
    (hq : F.Ancestor q x) (lt : p < q) : F.Ancestor p q :=
  ParentForest.ancestor_of_zeroY (ZeroY.Forest.ancestor_of_common_target F.parent_left
    (ParentForest.ancestor_to_zeroY hp) (ParentForest.ancestor_to_zeroY hq) lt)

private theorem along {F : ParentForest} {g : Nat → Nat}
    (paths : ∀ {i}, i < l → F.Ancestor (g i) (g (i+1)))
    (hpq : p < q) (hq : q ≤ l) : F.Ancestor (g p) (g q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hpq) with rfl|lt
    · exact paths hq
    · exact (ih lt (by omega)).trans (paths hq)

private theorem live_moved
    (a : Live s B n D f t) (hcu : c < u) (hu : u < n)
    (last : x = t.values.length-1)
    (bot : Bottom (word t) (word v) (f c) (f u) x)
    (chain : (word t).row.forest.Ancestor y x)
    (above : ∀ i, i < n → f i + 1 < y)
    (hp : p < n+(u-c)) :
    let h := move f c u x p
    h + 1 < y + (x-f c) ∧
    (word v).row.forest.parent (h+1) = some h ∧
    2 ≤ height (word v).row (h+1) ∧
    (word v).row.forest.Ancestor (h+1) (y+(x-f c)) := by
  have hcy := above c (Nat.lt_trans hcu hu)
  have cy := chain.lt
  have hux := bot.last
  have cf := bot.cut
  have anc : (word t).row.forest.Ancestor (f c) x := by
    rw [last]
    exact (ParentForest.Ancestor.direct (a.follower (Nat.lt_trans hcu hu))).trans
      (a.active (Nat.lt_trans hcu hu))
  have target := before_last anc chain (by omega)
  have xy := bot.path (Nat.le_refl _) cy target
  rw [show f c+(x-f c) = x by omega] at xy
  dsimp only [move]
  by_cases hpu : p < u
  · rw [if_pos hpu]
    have hn := Nat.lt_trans hpu hu
    have fp := a.separated hpu hu
    have anc' : (word t).row.forest.Ancestor (f p+1) (f u) :=
      before_last (a.active hn)
        ((ParentForest.Ancestor.direct (a.follower hu)).trans (a.active hu)) fp
    have seam := (parent_ancestors (Nat.le_of_lt hux) bot.pre bot.seam _).mp anc'
    refine ⟨by omega,?_,?_,seam.trans xy⟩
    · rw [← bot.pre _ (by omega)]
      exact a.follower hn
    · rw [← bot.height _ (by omega)]
      exact a.height hn
  · have hn : p-(u-c) < n := by omega
    have l := Scale.monotone a.scale.increasing (by omega : c ≤ p-(u-c)) hn
    have fp := above _ hn
    have anc' : (word t).row.forest.Ancestor (f (p-(u-c))+1) x := by
      rw [last]
      exact a.active hn
    rw [if_neg hpu,Price.old_of_ge l,
      show f (p-(u-c)) + (x-f c) + 1 = f (p-(u-c)) + 1 + (x-f c) by omega]
    refine ⟨by omega,?_, Nat.le_trans (a.height hn) (bot.raise _ (by omega) (by omega)),?_⟩
    · rw [bot.copy _ (by omega) (by omega),a.follower hn,Option.map_some,Price.old_of_ge l]
    · exact bot.path (by omega) cy (before_last anc' chain fp)

theorem expend (a : Fuel 1 2 n D f t (l+1))
    (hcu : c < u) (hu : u < n)
    (last : x = t.values.length-1) (len : t'.values.length = x+1)
    (pay : Payment (word t) (word t') (f u) x k (actual k j) (f c))
    (root : findBadRoot t'.values t'.legal x = some ⟨k,actual k j,f c⟩)
    (scale : Scale.Models 2 1 (n+(u-c)) (Scores.copy D c u k j)
      (scores (word (expand t' 1))) (move f c u x))
    (hi : Top (n+(u-c)) (Scores.copy D c u k j) (move f c u x) (expand t' 1)) :
    ∃ v, ExpansionPath (expand t' 1) v ∧
      Fuel 1 2 (n+(u-c)) (Scores.copy D c u k j) (move f c u x) v l ∧
      Top (n+(u-c)) (Scores.copy D c u k j) (move f c u x) v := by
  obtain ⟨g,gl,first,chain⟩ := a.tail
  let b := expand t' 1
  have endpt := a.inside hu
  have ux : f u < x := by omega
  have bot := above_bottom len pay root (a.scale.increasing hcu hu) ux (by unfold actual; split <;> omega)
  have last' := chain (Nat.lt_succ_self l)
  rw [gl,← last] at last'
  have gap := last'.lt
  have mono : ∀ p q, p ≤ q → q ≤ l → g p ≤ g q := by
    intro p q hpq hq
    rcases Nat.eq_or_lt_of_le hpq with rfl|lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (along chain lt (by omega)).lt
  have above : ∀ i, i < n → f i + 1 < g l := fun _ hi =>
    Nat.lt_of_lt_of_le (first hi) (mono 0 l (Nat.zero_le _) (Nat.le_refl _))
  let z := g l + (x-f c)
  let v := b.take (z+1)
  have span : z+1 ≤ b.values.length := by
    have e : t'.values.length-1 = x := by omega
    have r : findBadRoot t'.values t'.legal (t'.values.length-1) = some ⟨k,actual k j,f c⟩ :=
      by rw [e]; exact root
    unfold z b
    rw [expanded_length r,e]
    omega
  have out : v.values.length - 1 = z := by
    have lenv : v.values.length = z+1 := List.length_take.trans (Nat.min_eq_left span)
    rw [lenv]
    omega
  have pre : (word b).row.AgreesBelow (word v).row (z+1) := word_agrees
    (fun _ h => (List.getElem?_take_of_lt h).symm)
  have live := fun {i} (hi : i < n+(u-c)) =>
    live_moved a.toLive hcu hu last bot last' above hi
  refine ⟨v,path_take b (z+1),⟨⟨?_,?_,?_,?_,?_,fun pq qn => move_order a.toLive hcu hu ux pq qn⟩,
    fun i => g i + (x-f c),out.symm,?_,?_⟩,Top.keep hi le_rfl pre ?_⟩
  · refine scale.transport scale.increasing ?_
    intro k i j _ _ hj
    have h : move f c u x j + 1 < z := (live hj).1
    exact (score_agrees pre (by omega : move f c u x j < z+1) k).symm
  · intro i hi
    rw [out]
    exact (live hi).1
  · intro i hi
    have h : move f c u x i + 1 < z := (live hi).1
    rw [← pre.2 _ (by omega)]
    exact (live hi).2.1
  · intro i hi
    have h : move f c u x i + 1 < z := (live hi).1
    rw [← pre.height (by omega : move f c u x i + 1 < z+1)]
    exact (live hi).2.2.1
  · intro i hi
    rw [out]
    exact ParentForest.ancestor_prefix_forward _ _ _ pre.2 (live hi).2.2.2 (Nat.lt_succ_self _)
  · intro i hi
    change move f c u x i + 1 < g 0 + (x-f c)
    unfold move
    by_cases iu : i < u
    · rw [if_pos iu]
      have := first (Nat.lt_trans iu hu)
      omega
    · have hn : i-(u-c) < n := by omega
      have le := Scale.monotone a.scale.increasing (by omega : c ≤ i-(u-c)) hn
      rw [if_neg iu,Price.old_of_ge le]
      have := first hn
      omega
  · intro i hi
    have le := mono 0 i (Nat.zero_le _) (by omega)
    have ub := mono (i+1) l hi (Nat.le_refl _)
    have cut := first (Nat.lt_trans hcu hu)
    have path := bot.path (by omega : f c ≤ g i) (by omega : g (i+1) < x)
      (chain (by omega : i < l+1))
    exact ParentForest.ancestor_prefix_forward _ _ _ pre.2 path
      (by unfold z; omega : g (i+1)+(x-f c) < z+1)

  · intro i h
    have r : move f c u x i + 1 < z := (live h).1
    omega
end R5ZBareClock
