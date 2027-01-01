import R5ZFeeReturnHead
/-! 同父同档返回需要的真实私段只看到下一棵私段的末尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x i r m d L : ℕ} {H h g : Addr} {X : List ℕ}

theorem after_cons (l : r+1 < A.n) : after A r = records A (r+1)::after A (r+1) := by
  rw [after,after,show A.n-(r+1)=A.n-(r+1+1)+1 by omega,List.range'_succ,List.map_cons]

theorem before_more (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (l : r+d+1 < A.n)
    (e : records A (r+d+1) = (records A (r+1)).map (moved r d))
    (n : ∀ j, j ≤ r+1+L → ¬ A.Over r d j) :
    (after A (r+d+1)).take L ≤ predicted A r d r := by
  have y := before_bad (L:=L+1) o v u (fun j a => n j (by omega))
  rw [after_cons l,forecast,after_cons (by omega : r+1 < A.n),e,List.map_cons,List.take_succ_cons] at y
  exact ((consLe.mp y).resolve_left (lt_irrefl _)).2

def lowSpan (A : Table) (x : ℕ) (H : Addr) := max 2 (unroll (sep H x) (sections A x H)).length

def LowCheck (A : Table) (r d : ℕ) (H : Addr) :=
  ∀ j, j ≤ r+1+lowSpan A (r+d) H → ¬ A.Over r d j

theorem lower_test (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (l : r+d+1 < A.n) (e : records A (r+d+1) = (records A (r+1)).map (moved r d))
    (n : LowCheck A r d H) (p : Entry A r d (r+1) r m H) (z : 0 < H.deg)
    (k : Quiet A r r ground (initial H r)) : Quiet A (r+d) (r+d) ground (initial H (r+d)) := by
  have b := before_more (L:=2) o v u l e (fun j t => n j (t.trans (Nat.add_le_add_left (le_max_left _ _) _)))
  have a := (quiet_test p.left z le_rfl).mp k
  have f : StrictMono (moveWord r d) := map_strict (map_strict (moved_strict r d))
  have y := b.trans_lt (f a)
  have move : (signal (r+2) r).map (moved r d) = signal (r+d+2) (r+d) := by
    simp only [signal,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,ground_fixed p,push_at,
      push_right (by omega : r ≤ r+2),Nat.add_right_comm r 2 d]
  rw [moveWord,List.map_cons,List.map_cons,List.map_nil,sep_move p,move] at y
  exact (quiet_test p.right z le_rfl).mpr (whole_lt y)

theorem lower_order (o : A.Ordered) (v : A.Return r (r+d)) (u : 0 < d)
    (l : r+d+1 < A.n) (e : records A (r+d+1) = (records A (r+1)).map (moved r d))
    (n : LowCheck A r d H) (p : Entry A r d (r+1) r m H) (z : 0 < H.deg)
    (k : Quiet A r r ground (initial H r)) (w : Quiet A (r+d) (r+d) ground (initial H (r+d))) :
    sections A (r+d) H ≤ (sections A r H).map (moveWord r d) := by
  let S := sections A (r+d) H
  let T := unroll (sep H (r+d)) S
  have b := before_more (L:=T.length) o v u l e (fun j t => n j (t.trans (Nat.add_le_add_left (le_max_right _ _) _)))
  obtain ⟨X,a⟩ := sections_spec p.left z k
  obtain ⟨Y,c⟩ := sections_spec p.right z w
  obtain ⟨j,h⟩ := a.forecasted p
  rw [j,c.split] at b
  change (T ++ Y).take T.length ≤ _ at b
  rw [List.take_left] at b
  have cap : Spread (sep H (r+d)) S [] := ⟨c.well.body,by simp⟩
  refine le_of_not_gt fun t => b.not_gt ?_
  have bad := (h.unpack cap).mpr (.inl t)
  simp only [splice,List.append_nil] at bad;exact bad
end
end R5Z.Fee
