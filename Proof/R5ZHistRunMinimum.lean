import R5ZHistRunRows
/-! 实列的非增性、早父和内件成形由供应列传入最低补链。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p q i : ℕ} {A P R : Stack} {a b c : Column} {H : Forest} {r : Row Key}

theorem pair_line (l : p ≤ z) (k : z < x) : Line x (pair z p) := by
  refine ⟨by simp [pair],?_,?_,?_⟩
  · simp [Earlier,pair,k,l.trans_lt k]
  · change Noninc [toLex (z,relKey x Tree.empty),toLex (p,relKey x Tree.empty)]
    simpa [Noninc] using (show toLex (p,relKey x Tree.empty) ≤ toLex (z,relKey x Tree.empty) from
      Prod.Lex.le_iff.mpr (l.lt_or_eq.imp_right (fun h => ⟨h,le_rfl⟩)))
  simp [pair,fit_empty]

theorem floor_fit {j : ℕ} (l : p ≤ z) (e : relKey z H = floorFee j p) : Fit (z+1) H := by
  have eq : H = mount z (floorFee j p) := by
    rw [← e];exact ((mount_relative z 0 H).trans (shift_zero _ H)).symm
  rw [show H = forest (List.replicate j (pair z z) ++ [pair z p]) from cols_inj (by rw [eq,floor_cols];rfl)]
  refine make_fit ?_
  intro P c T h
  have m : c ∈ List.replicate j (pair z z) ++ [pair z p] := by rw [h];simp
  rcases List.mem_append.mp m with y|y
  · rw [(List.mem_replicate.mp y).2];exact pair_line le_rfl (by omega)
  rw [List.mem_singleton.mp y];exact pair_line l (by omega)

theorem short_tail (x : ℕ) (n : Noninc (tokens r)) : Noninc (tokens (shortRest x r)) := by
  cases r using List.reverseRecOn with
  | nil => exact n
  | append_singleton L a _ =>
    rw [append_short _ _ _ (by simp),tokens_append]
    rw [tokens_append,Noninc,List.pairwise_append] at n
    refine List.pairwise_append.mpr ⟨n.1,by exact List.pairwise_singleton _ _,?_⟩
    intro b u v m
    change v ∈ [toLex (floorLast x a)] at m
    rw [List.mem_singleton.mp m]
    refine le_trans ?_ (n.2.2 b u (toLex a) List.mem_cons_self)
    exact Prod.Lex.le_iff.mpr (.inr ⟨by rw [floorLast];split <;> rfl,floor_below _ _⟩)

theorem short_first (x : ℕ) (e : ∀ v ∈ r, v.1 < x) : ∀ v ∈ shortRest x r, v.1 < x := by
  cases r using List.reverseRecOn with
  | nil => exact e
  | append_singleton L a _ =>
    rw [append_short _ _ _ (by simp)]
    intro v m
    rcases List.mem_append.mp m with h|h
    · exact e _ (List.mem_append.mpr (.inl h))
    change v ∈ [floorLast x a] at h
    rw [List.mem_singleton.mp h,show (floorLast x a).1 = a.1 by rw [floorLast];split <;> rfl]
    exact e _ (by simp)

theorem min_sorted (h : Line z c) (i : ℕ) : Noninc (tokens (minRow z c i)) := by
  have y := h.ord
  rw [minRow,tokens_append,Noninc,List.pairwise_append]
  refine ⟨?_,short_tail _ (by rw [rest,tokens_drop];exact y.drop),?_⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (cutQuery_noninc _ _)
    intro a b l; exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,l⟩)
  intro u m v k
  obtain ⟨a,r,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp r
  obtain ⟨e,f,rfl⟩ := List.mem_map.mp k
  exact Prod.Lex.le_iff.mpr (.inl (short_first z (old_tail h.ear _) e f))

theorem next_line (h : Line z c) (e : nextMin z c = some a) : Line (z+1) a := by
  have m : (closeLevel z c)[0]? = some a := by rw [close_eq,e];rfl
  have inn : ∀ b ∈ a, Fit (z+1+1) b.2 := by
    rintro ⟨p,F⟩ v
    rcases chain_height m v with ⟨_,_,k,rfl⟩|⟨q,j,_,l,t⟩
    · exact (fit_shift (Nat.le_succ z)).mpr (h.inner _ k)
    exact floor_fit (by omega) t
  have ne : a ≠ [] := by
    have t := next_low e (by simp [Noninc] : Noninc ([] : List Key)) (nil_le_list _)
    rintro rfl; rw [PhysBT.send,if_neg (List.not_lt_nil _),BT.g,rest,List.head?_drop,pos,cursor_nil_right] at t; contradiction
  refine ⟨ne,?_,?_,inn⟩
  · intro y u
    have k : (y.1,relKey (z+1) y.2) ∈ priceRow (z+1) a := List.mem_map.mpr ⟨_,u,rfl⟩
    rw [nextMin] at e
    cases g : mark (priceRow z c) with
    | none => rw [g] at e;contradiction
    | some i =>
      simp only [g] at e
      split at e
      · contradiction
      cases e
      rw [min_relative _ _ g,minRow] at k
      rcases List.mem_append.mp k with w|w
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp w
        have : z = y.1 := congrArg Prod.fst eq
        omega
      exact Nat.lt_succ_of_lt (short_first z (old_tail h.ear _) _ w)
  rw [nextMin] at e
  cases g : mark (priceRow z c) with
  | none => rw [g] at e;contradiction
  | some i =>
    simp only [g] at e
    split at e
    · contradiction
    cases e
    rw [min_relative _ _ g];exact min_sorted h _

theorem min_fit (h : Line z c) : Fit z (forest (c :: closeLevel z c)) := by
  induction m : debt (priceRow z c) using Nat.strongRecOn generalizing z c with
  | ind i ih =>
    rw [close_eq,fit_cons]
    refine ⟨h,?_⟩
    cases e : nextMin z c with
    | none => exact fit_empty _
    | some a => exact ih _ ((debt_min e).trans_eq m) (next_line h e) rfl

end R5Z.HistRun
