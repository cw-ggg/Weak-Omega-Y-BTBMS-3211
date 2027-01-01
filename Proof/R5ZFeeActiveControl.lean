import R5ZFeeActiveShift
/-! 若早控制跨过落点保持相等，首败拉回到更早的真实列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {r L t : ℕ}

theorem backwards (a : x ≤ r) (s : A.Slide A x L (r+d+1))
    (y : A.Return (r+L) (r+L+d)) : A.Return r (r+d) := by
  intro h i l
  have k := (pushMono x L) l
  rw [push_right a] at k
  have g : A (h.map (push x L)) (push x L i) (push x L r) ↔
      A (h.map (push x L)) (push x L i) (push x L (r+d)) := by
    rw [push_right a,push_right (a.trans (Nat.le_add_right _ _)),Nat.add_right_comm r d L]
    exact y k
  exact ⟨fun z => s.reflect (Nat.lt_succ_self _) (g.mp (s.carry (by omega : r < r+d+1) z)),
    fun z => s.reflect (by omega : r < r+d+1) (g.mpr (s.carry (Nat.lt_succ_self _) z))⟩

theorem commute_records (a : x ≤ r) (L d : ℕ) (T : Symbol) :
    (T.map (moved x L)).map (moved (r+L) d) = (T.map (moved r d)).map (moved x L) := by
  rw [List.map_map,List.map_map]
  have z := Table.commute a d L
  apply List.map_congr_left
  intro y _
  have k := congrFun z (ofLex y).1
  simp only [Function.comp_apply] at k
  simp only [Function.comp_apply,moved,entry,ofLex_toLex,Addr.map_map,z,k]

/-- 在早控制覆盖首败时刻的范围中，只用到这一个上界。 -/
def Until (A : Table) (x L X : ℕ) := ∀ i, i+L ≤ X → ¬ A.Over x L i

theorem no_match_aux (o : A.Ordered) (f : First A (r+L) d (t+L)) (l : 0 < L)
    (a : x ≤ r) (s : A.Slide A x L (r+d+1)) (b : Until A x L (t+L+d)) : False := by
  have rt := (over_root f.over).1
  have u := backwards a s rt
  have n := f.over.bound_end
  have h := f.over.start
  have w := f.over.width
  obtain ⟨_,_,pre,lt⟩ := (over_iff o rt w).mp f.over
  have hi := (f.within o).2
  have base : A.Return x (x+L) := fun ⦃_ _⦄ y => (s.late (by omega : x < r+d+1) le_rfl y).symm
  have eq : ∀ i, r < i → i ≤ t → records A (i+d) = (records A i).map (moved r d) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro ir it
      have v := record_slide s (a.trans_lt ir) (by omega : i < r+d+1)
      have up : records A (i+d+L) ≤ (records A (i+d)).map (moved x L) := by
        by_contra! c
        apply b (i+d) (by omega)
        refine (over_iff o base l).mpr ⟨by omega,by omega,?_,c⟩
        intro j j0 j1
        rcases le_or_gt j (r+d) with e|e
        · exact record_slide s j0 (Nat.lt_succ_iff.mpr e)
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
        rw [Nat.add_right_comm k d L,pre _ (by omega) (by omega),
          record_slide s (by omega : x < k) (by omega),commute_records a,ih k (by omega) (by omega) (by omega)]
      have low : records A (i+d) ≤ (records A i).map (moved r d) := by
        by_contra! c
        have bad := (over_iff o u w (j:=i)).mpr ⟨ir,by omega,fun j y z => ih j z y (by omega),c⟩
        have := f.time bad;omega
      have rev : (records A (i+L)).map (moved (r+L) d) ≤ records A (i+d+L) := by
        rw [Nat.add_right_comm i d L]
        rcases it.eq_or_lt with rfl|y
        · exact lt.le
        exact (pre _ (by omega) (by omega)).symm.le
      rw [v,commute_records a] at rev
      exact le_antisymm low ((map_strict (moved_strict x L)).le_iff_le.mp (rev.trans up))
  have up : records A (t+d+L) ≤ (records A (t+d)).map (moved x L) := by
    by_contra! c
    apply b (t+d) (by omega)
    refine (over_iff o base l).mpr ⟨by omega,by omega,?_,c⟩
    intro j j0 j1
    rcases le_or_gt j (r+d) with e|e
    · exact record_slide s j0 (Nat.lt_succ_iff.mpr e)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    rw [Nat.add_right_comm k d L,pre _ (by omega) (by omega),
      record_slide s (by omega : x < k) (by omega),commute_records a,eq k (by omega) (by omega)]
  rw [record_slide s (by omega : x < t) (by omega),commute_records a] at lt
  rw [Nat.add_right_comm t d L,eq _ (by omega) le_rfl] at up
  exact lt.not_ge up
end
end R5Z.Fee.Pieces.Forest.Active
