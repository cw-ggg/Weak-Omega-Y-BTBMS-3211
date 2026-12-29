import R5TriTargetStrict

/-! Two concrete cofinal sequences. Neither cofinality assertion uses a cut hypothesis. -/
set_option autoImplicit false
namespace R5TriTarget
open IBLP IBLP.WF030 IBLP.Shift OmegaY.PTO
open R5TriStart.Tiles (whole earlier raw)

theorem first_tile (d : ℕ) : whole d 1 = F d := by
  change IBLP.Shift.Tiles.root2 ++ _ = _
  rw [YNext.Inside.LongTiles.start,expand_zero,F_succ d,List.dropLast_concat]

theorem interlace (d : ℕ) : R (F d) < R (op (F (d+1)) 8) ∧
    R (op (F (d+1)) 8) < R (F (d+1)) := by
  refine ⟨proper_lt (sound030.ofPath (branch (d+1) 0)) ?_ ?_,branch_lt (d+1) 0⟩
  · rw [←raw,←first_tile d]
    exact earlier d (by decide)
  intro h
  have q := (earlier d (show 2 ≤ 8 by decide)).length_le
  change F d = op (F (d+1)) 8 at h
  rw [←raw,←first_tile d] at h
  rw [←h,R5TriStart.Tiles.step d 1,List.length_append,List.length_cons] at q
  have u := (R5TriStart.Tiles.prefix_floor d 1).length_le
  omega

theorem eight_lub : IsLUB (Set.range fun d => R (op (F (d+1)) 8)) (R J) := by
  constructor
  · rintro _ ⟨d,rfl⟩
    exact ((interlace d).2.trans (leaf_lt _)).le
  intro a h
  rw [J_sup]
  exact Ordinal.iSup_le fun d => (interlace (d+2)).1.le.trans (h ⟨d+2,rfl⟩)

theorem one_lub : IsLUB (Set.range fun d => mu (d+1) 1) omegaType := by
  constructor
  · rintro _ ⟨d,rfl⟩
    have h : mu (d+1) 1 < b (d+2) :=
      (Fair.type_eq_mu (d+1) 0).symm.trans_lt (fixed_fair_lt (d+1) 0)
    exact h.le.trans (rho_lt (root _)).le
  intro a h
  apply (seeds_cofinal 1).2
  rintro _ ⟨d,rfl⟩
  exact (one_round d).trans (h ⟨d,rfl⟩)

theorem eight_strict : StrictMono (fun d => R (op (F (d+1)) 8)) :=
  strictMono_nat_of_lt_succ fun d => (interlace d).2.trans (interlace (d+1)).1

theorem one_strict : StrictMono (fun d => mu (d+1) 1) := by
  apply strictMono_nat_of_lt_succ
  intro d
  have l : mu (d+1) 1 < b (d+2) :=
    (Fair.type_eq_mu (d+1) 0).symm.trans_lt (fixed_fair_lt (d+1) 0)
  exact l.trans_le (one_round (d+1))

/-- The reverse comparison is unconditional and has an explicit two-arity offset. -/
theorem eight_to_one (K : ℕ) (p : 0 < K) : R (op (F K) 8) < mu (K+2) 1 :=
  ((branch_lt K 0).trans (YNext.Omega.F_strict K p)).trans_le (one_round (K+1))

/-- Direct proof using only the two fixed-parameter cofinal sequences. -/
theorem paired (g : ∀ K, 0 < K → Cuts K) : omegaType = R J := by
  apply le_antisymm
  · apply one_lub.2
    rintro _ ⟨d,rfl⟩
    exact ((g (d+1) (by omega)).strict (by omega)).le.trans (eight_lub.1 ⟨d,rfl⟩)
  apply eight_lub.2
  rintro _ ⟨d,rfl⟩
  exact (eight_to_one (d+1) (by omega)).le.trans (one_lub.1 ⟨d+2,rfl⟩)

end R5TriTarget
