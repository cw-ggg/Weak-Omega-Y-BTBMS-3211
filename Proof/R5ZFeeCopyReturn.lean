import R5ZFeeFillCopy
/-! 同形副列的原生返回。首次严格未触名时，局部许可阻止任一后副列在其首后裔触名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d x i u v m f y : ℕ} {g h : Addr}

theorem record_bit (r : records A x = records A y) (p : A h i x) : A h i y := by
  obtain ⟨a,t,u,l⟩ := cell_above p
  have v := ((has _).mp t).bit
  rw [r] at t
  have w := ((has _).mp t).bit
  rcases u.eq_or_lt with e|e
  · exact Table.lower (e.symm ▸ w : A (ofLex a).2 i y) (Table.loc p) l
  exact (Table.branch w e l).mpr ((Table.branch v e l).mp p)

theorem record_same (r : records A x = records A y) : col A x = col A y :=
  column_eq fun _ _ => ⟨fun p => record_bit r p,fun p => record_bit r.symm p⟩

theorem copy_first (o : A.Ordered) (k : Local A q) (a : q ≤ x) (b : x ≤ y) (z : y+1 < A.n)
    (r : records A x = records A y) (c : m < x) (t : records A (x+1) < signal x m) :
    records A (y+1) < signal y m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
  rcases Nat.eq_zero_or_pos d with rfl|d0
  · exact t
  have p : A.Return x (x+d) := by intro h i _;rw [record_same r]
  have u := (anchor o p d0 (by omega)).mp (fun _ => k a)
  rw [forecast,after_cons z,after_cons (by omega : x+1 < A.n),List.map_cons] at u
  have e : (signal x m).map (moved x d) = signal (x+d) m := by
    have g : ground.map (push x d) = ground := ground_map (by omega)
    simp only [signal,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,push_left c,push_at,g]
  exact ((consLe.mp u.le).elim le_of_lt (fun a => a.1.le)).trans_lt ((map_strict (moved_strict x d) t).trans_eq e)

theorem copy_signal (o : A.Ordered) (k : Local A q) (l : q ≤ f) (p : Issuer A f m h)
    (t : after A f < limit f m h) (r : records A u = mirror f m h) (z : u+1 < A.n) :
    records A (u+1) < signal u m := by
  have b := ((mirror_iff p).mp r).choose_spec.1
  have d := b.direct.1.left
  have v := (test_two (by omega : f+2 < A.n) m h).mp t
  have low : records A (f+1) = mirror f m h := by
    rcases (show f+1 ≤ u from d).eq_or_lt with c|c
    · rw [c,r]
    have y := record_before o c (fun ⦃_ _⦄ y => Nat.lt_succ_iff.mpr (b.direct.2 ⟨_,y⟩))
    exact (v.resolve_left (fun e => e.not_ge (r.symm.trans_le y))).1
  exact copy_first o k (Nat.le_succ_of_le l) d z (low.trans r.symm)
    (p.direct.1.left.trans (Nat.lt_succ_self _)) (v.resolve_left low.not_lt).2
end
end R5Z.Fee.Pieces
