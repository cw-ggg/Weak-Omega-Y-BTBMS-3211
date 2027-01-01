import R5ZSelfWindowMarker
/-! 首空列后接 n+1 列双宿主、单宿主，恰好刻画第 n+1 支到母项的半开区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfWindow
open R5ZSelfRank (dst array)
open R5ZFullPairRank (row)
open R5Z.Phys (board tokens board_lt board_le tokens_inj)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Z.Cantor.Queries.LiftRun.Tower (image)
open R5ZYLiftPosition (weak)
open Ordinal
noncomputable section

theorem boardPrefix {p q : List BTBMS.Column} : board p <+: board q ↔ p <+: q := by
  refine ⟨fun h => ?_,fun h => h.map tokens⟩
  rw [List.prefix_iff_eq_take] at h ⊢
  rw [board,board,List.length_map,←List.map_take] at h
  exact List.map_injective_iff.mpr tokens_inj h

theorem rowNested {n j : ℕ} (h : n ≤ j) : (array (n+1)).cols <+: (array (j+1)).cols := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    apply ih.trans
    rw [←written (j+1),segment];exact ⟨_,rfl⟩

theorem rowCut (n : ℕ) (x : Cut) : (array (n+1)).cols <+: x.val.val.cols ↔
    R (line n) ≤ R x ∧ R x < R dst := by
  have p : (line n).val.val = .node (array (n+1)).cols := written n
  constructor
  · intro h
    obtain ⟨t,e⟩ := (rowNested (Nat.zero_le n)).trans h
    rw [←not_lt,R5TriProbe.compare,not_lt,R5TriProbe.compare,p,R5ZSelfRank.right]
    generalize x.val.val = f at h e ⊢
    cases f with
    | node cs =>
      refine ⟨(board_le _ _).mpr (le_of_not_gt (boardPrefix.mpr h).le),?_⟩
      change [[],row 0 0 true] ++ t = cs at e
      rw [←e]
      change BTBMS.Tree.node ([] :: row 0 0 true :: t) <
        (BTBMS.Tree.node [[],row 0 0 true ++ [(0,.empty)]] : BTBMS.Forest)
      rw [board_lt]
      exact List.Lex.cons (.rel (show tokens (row 0 0 true) < tokens (row 0 0 true ++ [(0,.empty)]) by decide +kernel))
  rintro ⟨l,u⟩
  rw [←cofinal] at u
  obtain ⟨j,g⟩ := Ordinal.lt_iSup_iff.mp u
  have k := increasing.lt_iff_lt.mp (l.trans_lt g)
  rw [←not_lt,R5TriProbe.compare,not_lt,p] at l
  rw [R5TriProbe.compare,written] at g
  generalize x.val.val = f at l g ⊢
  cases f with
  | node cs =>
    exact boardPrefix.mp (convex (boardPrefix.mpr (rowNested k.le)) ((board_le _ _).mp l)
      ((board_lt _ _).mp g).le)

theorem ordinaryCut (x : Cut) : [[],row 0 0 true] <+: x.val.val.cols ↔
    OmegaY.PTO.rho (weak 2) ≤ R x ∧ R x < R dst := by
  rw [R5Z.Cantor.Queries.LiftRun.Tower.rank_all,←ground];exact rowCut 0 x

theorem entire (x : Cut) : R x < R dst ↔
    R x < OneY.PairPTO.seedRank 3 ∨ [[],row 0 0 true] <+: x.val.val.cols := by
  rw [ordinaryCut,←R5ZFullPairRank.Height.position 1]
  have h := splitHere.1
  rw [←R5Z.Cantor.Queries.LiftRun.Tower.rank_all] at h
  exact ⟨fun l => (lt_or_ge (R x) (OmegaY.PTO.rho (weak 2))).imp_right (fun t => ⟨t,l⟩),
    fun m => m.elim (fun l => l.trans h) And.right⟩
end
end R5ZSelfWindow
