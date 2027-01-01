import R5ZSelfReverseGate
/-! 保留整个普通前缀的区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfReverse
open R5ZSelfRank (array dst)
open R5ZSelfWindow (line slots strip)
open R5PointAnchor (child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5ZFullPairRank (row pair)
open R5ZFan (lowRoot rootBT)
open R5Z.Phys (board_lt board_le)
open BTBMS Ordinal
noncomputable section
variable {x : Cut} {n : ℕ}

def Ext (n : ℕ) (x : Cut) := (strip n 1).cols <+: x.val.val.cols

theorem interval : Ext n x ↔ R (slim n) ≤ R x ∧ R x < R (gate n) := by
  rw [←not_lt,R5TriProbe.compare,R5TriProbe.compare,slim,slots,written,not_lt]
  have eq : Tree.node x.val.val.cols = x.val.val := by cases x.val.val;rfl
  unfold Ext
  conv => rhs;rw [←eq]
  rw [strip,board_lt,board_le]
  exact R5ZBareReverse.cylinder (a:=(array n).cols) (p:=[pair n,(n,.empty)])

theorem space (n : ℕ) : R (slim n) < R (gate n) := by
  refine ((interval (x:=slim n) (n:=n)).mp ?_).2
  rw [Ext,slim,slots]

theorem fixed (n : ℕ) : ω ^ R (gate n) = R (gate n) := by
  apply (R5ZFan.leaf_iff _).mp
  rw [written]
  have low : lowRoot ∉ (List.range n).map (fun i => row i 0 true) := by
    intro h
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    simp [row,lowRoot] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R5Global.Level.RawClean,R4Validity.columns,array,Tree.cols,Tree.cols]
    simp [R4Validity.col_nil,row]
    exact fun h => List.cons_ne_nil _ _ ((R4Validity.col_nil _).mp h.symm)
  · simp only [array,Tree.cols,List.cons_append,List.mem_cons,List.mem_append,low,false_or]
    simp [lowRoot]
  simp [array,Tree.cols,rootBT]

theorem lower (n : ℕ) : R (line n) < R (slim (n+1)) := (R5ZSelfWindow.sandwich n 1).1

theorem upper (n : ℕ) : R (gate n) < R (line n) :=
  (gate_le n).trans_lt (R5PointAnchor.smaller (R5ZSelfWindow.active n).ne _)

theorem later (n : ℕ) : R (gate n) < R (slim (n+1)) := (upper n).trans (lower n)

theorem old (n : ℕ) : OneY.PairPTO.seedRank 3 ≤ R (slim (n+1)) := by
  rw [←R5ZFullPairRank.Height.position 1,R5Z.Cantor.Queries.LiftRun.Tower.rank_all,←R5ZSelfWindow.ground]
  exact (R5ZSelfWindow.increasing.monotone (Nat.zero_le n)).trans (lower n).le

theorem inside (n : ℕ) : R (gate n) < R (R5ZHZYCover.branch 1 0) := by
  have a := (upper n).trans ((R5ZSelfWindow.below n).trans R5ZSelfRank.bracketB.2)
  rw [R5ZHZYCover.branch,R5ZFullPairRank.zero];exact a

theorem physical (h : Ext n x) : R5ZHZYPhys.P 2 0 x.val.val := by
  have b := (interval.mp h).2.trans (inside n)
  apply R5ZHZYPhys.before 1 0 x.val.property
  rw [←R5ZHZYCover.spelling,←R5TriProbe.compare];exact b
end
end R5ZSelfReverse
