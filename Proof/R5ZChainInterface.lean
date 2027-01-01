import R5ZChainTarget
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open R5WEqualityWindow (atTerm termRank)
open R5TriProbe (R)
open R5Translator (EqualRank)
open OmegaY.PTO (rho)
open Ordinal

/-- 零支越过正纯末级后要多跳一项。 -/
def index : ℕ → ℕ → ℕ
  | 0,n => n+2
  | _+1,n => n+1

def candidate : ℕ → ℕ → List ℕ
  | 0,n => Small.tailWord n
  | d+1,n => R5ZCheck.Drops.word d n

abbrev ordinary (d n : ℕ) := R5PointAnchor.child (atTerm d) (index d n)

theorem bracket (d n : ℕ) : (branch d n).val.val < candidate d n ∧
    candidate d n < (branch d (n+1)).val.val := by
  cases d with
  | zero => exact Small.bracket n
  | succ d => exact Connect.sandwich _ _

theorem ord_live (d : ℕ) : R5PointAnchor.Live (R5PointAnchor.code (atTerm d)) := by
  change R5PointAnchor.Live (R4Validity.enc (R5WEqualityWindow.term d).val)
  rw [R5WEqualityWindow.forest]
  simp only [R4Validity.enc_node,R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil]
  exact ⟨_,_,_,_,rfl⟩

theorem ordinary_path (d n : ℕ) : R5TriProbe.follow R5WReselectReview.point.val
    [d,index d n] = some (ordinary d n).val.val := by
  rw [R5TriProbe.follow_cons,R5WEqualityWindow.expand,Option.bind_some,R5TriProbe.follow_cons]
  change (BTBMS.expand (atTerm d).val.val _).bind some = _
  rw [R5PointAnchor.expand,Option.bind_some]

theorem ordinary_limit (d : ℕ) : (⨆ n, R (ordinary d n)) = termRank d := by
  rw [← R5TriProbe.at_term,R5PointAnchor.rank_limit (ord_live d)]
  refine le_antisymm (Ordinal.iSup_le fun n => Ordinal.le_iSup _ (index d n)) ?_
  apply Ordinal.iSup_le;intro n
  exact ((R5PointAnchor.increasing (ord_live d)).monotone
    (show n ≤ index d n by cases d <;> simp [index])).trans (Ordinal.le_iSup _ n)

theorem ordinary_inc (d : ℕ) : StrictMono (fun n => R (ordinary d n)) := by
  intro i j l
  apply R5PointAnchor.increasing (ord_live d)
  cases d <;> simp [index,l]

theorem candidate_inc (d : ℕ) : StrictMono (candidate d) := by
  apply strictMono_nat_of_lt_succ;intro n
  exact (bracket d n).2.trans (bracket d (n+1)).1

theorem rank_test {d n : ℕ} (y : GeneratedExpr) (e : y.val.val = candidate d n) :
    rho (branch d n) < rho y ∧ rho y < rho (branch d (n+1)) := by
  rw [compare,compare,e];exact bracket d n

def smallNode (n : ℕ) := (Small.ten n).choose

theorem small_eq (n : ℕ) : (smallNode n).val.val = candidate 0 n := (Small.ten n).choose_spec

theorem small_limit : (⨆ n, rho (smallNode n)) = rho (native 0) := by
  rw [← branch_limit]
  exact le_antisymm (Ordinal.iSup_le fun n =>
    (rank_test _ (small_eq n)).2.le.trans (Ordinal.le_iSup _ _))
    (Ordinal.iSup_le fun n => (rank_test _ (small_eq n)).1.le.trans (Ordinal.le_iSup _ _))
end
end R5ZChain
