import R5ZFeeForestCut
/-! 同胞间只在根记录相等时看返回，并且只读至后树末格。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x y i j u v m f q d r k n : ℕ} {s t : Symbol} {U V X Y : Word}

theorem stays (A : Table) (x d : ℕ) : (records A x).map (moved x d) = records A x := by
  refine map_self fun y b => ?_
  have t := ((has y).mp b).bit
  rw [moved,early_map t (Table.lt t),push_left (Table.lt t)];rfl

theorem after_exit (o : A.Ordered) (p : RootRange A s x y) :
    ∃ W, after A x = rows A (x+1) y ++ W ∧ Exit s W := by
  refine ⟨rows A y A.n,?_,fun _ _ l => rows_exit o p l⟩
  rw [← rows_split _ p.nonempty p.bound,← rows_take (p.nonempty.trans_le p.bound) le_rfl,
    List.take_of_length_le (by rw [after_len])]

theorem same_return (o : A.Ordered) (l : x < u) (a : RootRange A s x y)
    (b : RootRange A s u v) (h : Clear A x u v) :
    rows A (u+1) v ≤ run A x (u-x) (x+1) y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have w : A.Return x (x+d) := by
    intro g i _;rw [record_same (a.starts.trans b.starts.symm)]
  rw [Clear,Nat.add_sub_cancel_left] at h
  have m := b.nonempty
  have e := before_bad (L:=v-(x+d+1)) o w (by omega) (fun j t => h j (by omega))
  rw [rows_take m b.bound] at e
  obtain ⟨W,c,z⟩ := after_exit o a
  rw [forecast,c,List.map_append] at e
  rw [Nat.add_sub_cancel_left]
  have g : s.map (moved x d) = s := by rw [← a.starts,stays]
  have h0 := z.map x d
  rw [g] at h0
  have y0 : ∀ t ∈ run A x d (x+1) y, s < t := by
    intro t j
    obtain ⟨n,k,rfl⟩ := List.mem_map.mp j
    exact g.symm.trans_lt (map_strict (moved_strict x d) (rows_internal a _ k))
  by_contra! k
  have r := (extract y0 (rows_internal b) h0 (show Exit s [] by intro _ _ e;contradiction)).mpr (.inl k)
  rw [List.append_nil] at r
  exact e.not_gt r

theorem direct_return (o : A.Ordered) (l : x < u) (a : RootRange A (records A x) x y)
    (b : RootRange A (records A u) u v) (dx : Direct A m x) (du : Direct A m u)
    (h : records A x = records A u → Clear A x u v) :
    rows A u v ≤ run A x (u-x) x y := by
  rw [rows_cons b.nonempty,run_cons _ _ _ a.nonempty,stays]
  have e := record_before o l (fun ⦃_ _⦄ t => (du.2 ⟨_,t⟩).trans_lt dx.1.left)
  rcases e.lt_or_eq with u|u
  · exact consLe.mpr (.inl u)
  apply consLe.mpr
  exact .inr ⟨u,same_return o l a (by rw [← u];exact b) (h u.symm)⟩

theorem clear_first (w : First A q d r)
    (k : ∀ j, j + (u-x) < v → Pending q d r x (u-x) j → ¬ A.Over x (u-x) j) :
    Clear A x u v := fun j t y => k j t (pending_over w y) y

end
end R5Z.Fee.Pieces.Forest
