import R5ZFeeBoundaryOld
/-! 超过未满判据时仍在后树内，真正退出后的越界不影响收费。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

theorem above (x : ℕ) (T : Symbol) : records A x < entry x ground :: T := by
  cases e : records A x with
  | nil => exact List.Lex.nil
  | cons a V =>
    have h := (has a).mp (by rw [e];exact List.mem_cons_self)
    exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (Table.lt h.bit)))

theorem full (o : A.Ordered) (u : ¬ after A x < limit x m h) :
    ∃ y, A.BelowCol x y ∧ limit x m h ≤ (after A x).take (y-x) := by
  rcases (after_limit A x m h).mp u with l|⟨a,b⟩
  · have z : A.BelowCol x (x+1) := first_above o (by omega) fun i u v => by
      obtain rfl : i = x+1 := by omega
      exact (above x _).trans l
    refine ⟨_,z,?_⟩
    rw [after_cons (Table.bound z.choose_spec),Nat.add_sub_cancel_left,List.take_succ_cons]
    exact consLe.mpr (.inl l)
  have k : A.BelowCol (x+1) (x+2) := first_above o (by omega) fun i u v => by
    obtain rfl : i = x+2 := by omega
    exact (above (x+1) _).trans_le (le_of_not_gt b)
  have w := (show A.BelowCol x (x+1) from ⟨_,(mirror_low a).bit⟩).trans k
  refine ⟨_,w,?_⟩
  rw [after_cons (Table.bound (mirror_low a).bit),a,after_cons (Table.bound k.choose_spec),
    Nat.add_sub_cancel_left,List.take_succ_cons,List.take_succ_cons]
  exact consLe.mpr (.inr ⟨rfl,consLe.mpr ((le_of_not_gt b).lt_or_eq.imp_right fun z => ⟨z,bot_le⟩)⟩)

theorem private_order (o : A.Ordered) (w : A h m f) (e : col A f = col A (f+d)) (t : 0 < d)
    (P : Issuer A (f+d) m h) (l0 : 2 ≤ f) (n : Closed A) (a : after A f < limit f m h) :
    after A (f+d) < limit (f+d) m h ∧
    mirrors A (f+d) m h ≤ (mirrors A f m h).map (moveWord f d) := by
  have r : A.Return f (f+d) := by intro h i _;rw [e]
  have l : StrictMono (moveWord f d) := map_strict (map_strict (moved_strict f d))
  have y : after A (f+d) < limit (f+d) m h := by
    by_contra bad
    obtain ⟨y,u,c⟩ := full o bad
    have small := before_bad (L:=y-(f+d)) o r t (fun j b k =>
      n l0 e (interval o (.inr u) (Nat.add_lt_add_right k.start _) (by have := u.left;omega)) k)
    exact (c.trans small).not_gt ((l a).trans_eq (limit_move w d))
  obtain ⟨X,j,u⟩ := mirrors_spec a
  obtain ⟨Y,v,q⟩ := mirrors_spec y
  have s := u.move f d
  rw [mirror_move w] at s
  have g : forecast A f d = splice (mirror (f+d) m h) ((mirrors A f m h).map (moveWord f d)) (moveWord f d X) := by
    rw [forecast,j]
    change (unroll _ _ ++ X).map _ = _
    rw [List.map_append]
    change moveWord f d (unroll (mirror f m h) _) ++ _ = _
    rw [unroll_map,mirror_move w];rfl
  let T := mirrors A (f+d) m h
  let U := unroll (mirror (f+d) m h) T
  have b := before_bad (L:=U.length) o r t (by
    intro i b k
    have l := k.start
    have r : i+d < rawStop A (f+d) m h := by unfold rawStop;unfold U T at b;omega
    obtain ⟨u,v,r0,u0,v0⟩ := (raw_ranges o y).inside (by omega : f+d+1 ≤ i+d) r
    have w0 := ((raw_ranges o y).range r0).1
    have z := ((mirror_iff (show Issuer A (f+d) m h from P)).mp w0.starts).choose_spec.1.direct.1
    apply n l0 e _ k
    exact u0.eq_or_lt.elim (fun l => l ▸ z) (fun j => z.trans ((w0.span _).mpr ⟨j,v0⟩)))
  rw [g,v] at b
  change (U ++ Y).take U.length ≤ _ at b
  rw [List.take_left] at b
  have cap : Spread (mirror (f+d) m h) T [] := ⟨q.body,by simp⟩
  refine ⟨y,le_of_not_gt fun z => b.not_gt ?_⟩
  have bad := (s.unpack cap).mpr (.inl z)
  simp only [splice,List.append_nil] at bad;exact bad
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
