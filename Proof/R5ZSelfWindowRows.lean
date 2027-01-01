import R5ZSelfWindowBounds
/-! 末裸删去后的全部正支。逐列检查双重极限，确定紧邻支间的真实降价列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSelfWindow
open R5ZSelfRank (dst Local rows array live first limits)
open R5PointAnchor (child code)
open R5ZFullPairRank (row pair endSlot)
open R5Z.Cantor.Queries.LiftRun.Tower (image)
open R5TriProbe (R)
open R5Global.Layers.Eps (LastB)
open R5Global.Layers.ELimit (Double)
open R5Global.Layers hiding pair
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R4Validity (enc enc_node enc_empty col cell)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section

def line (n : ℕ) := child dst (n+1)

theorem ground : line 0 = image 2 := first

theorem increasing : StrictMono (fun n => R (line n)) :=
  fun _ _ h => R5PointAnchor.increasing live (Nat.succ_lt_succ h)

theorem below (n : ℕ) : R (line n) < R dst := R5PointAnchor.smaller live.ne _

theorem cofinal : (⨆ n, R (line n)) = R dst := by
  refine le_antisymm (Ordinal.iSup_le (fun n => (below n).le)) ?_
  rw [R5PointAnchor.rank_limit live]
  exact Ordinal.iSup_le fun n => ((R5PointAnchor.increasing live).monotone (Nat.le_succ n)).trans
    (Ordinal.le_iSup (fun i => R (line i)) n)

theorem written (n : ℕ) : (line n).val.val = array (n+1) := rows _

theorem segment (n : ℕ) : (line n).val.val = .node ((array n).cols ++ [row n 0 true]) := by
  rw [written,array,array,List.range_succ,List.map_append];rfl

theorem columns (n : ℕ) : (code (line n)).columns = .nil ::
    (List.range (n+1)).map (fun i => col (row i 0 true)) := by
  rw [code,written,array,enc_node,TBMSY.Band.list_columns,List.map_cons,List.map_map];rfl

theorem last (n : ℕ) : LastB (line n).val.val := by
  rw [LastB,R5Global.Level.RawClean]
  have g := columns n
  rw [code] at g
  rw [g,List.tail_cons,List.head?_cons]
  refine ⟨⟨rfl,?_⟩,?_,?_⟩
  · intro h;obtain ⟨i,_,e⟩ := List.mem_map.mp h
    simp [row,pair,endSlot,col,Column.ofEntries] at e
  · intro h;obtain ⟨i,_,e⟩ := List.mem_map.mp h
    simp [row,pair,endSlot,col,cell,enc_node,Expr.ofColumns,Column.ofEntries] at e
  rw [List.range_succ,List.map_append,List.map_singleton,← List.cons_append,List.getLast?_concat]
  simp [row,pair,endSlot,col,cell,enc_node,enc_empty,Expr.ofColumns,Column.ofEntries]

theorem one (n : ℕ) : 1 < R (line n) := by
  refine lt_of_lt_of_le ?_ (increasing.monotone (Nat.zero_le n))
  rw [ground,←R5Z.Cantor.Queries.LiftRun.Tower.rank_all,←OmegaY.Normalization.generated_rank]
  exact R5Z.Letter.above_one (R5ZYLiftPosition.epsilon (by decide : 1 ≤ 2)).2

theorem actual (n : ℕ) : ∃! t, Local (line n) t :=
  R5ZChain.RankBridge.window (zero_lt_one.trans (one n)) ((below n).trans R5ZSelfRank.shortBound)

def read (n : ℕ) := (actual n).choose

theorem localRead (n : ℕ) : Local (line n) (read n) := (actual n).choose_spec.1

theorem doubleLine (n : ℕ) : Double (R (line n)) := by
  have h := localRead n
  have f := R5ZChain.RankBridge.limit_of_last (last n) (one n)
  apply (ELimit.double h f).mp
  intro d
  obtain ⟨_,_,_,e⟩ := (ELimit.mark_iff h).mp d
  have y := congrArg (fun x : BTBMS.Forest => x.cols.getLast?) e
  conv at y => lhs;rw [segment,BTBMS.Tree.cols,List.getLast?_concat]
  simp [ELimit.peak,BTBMS.Tree.cols,row] at y

theorem doubleDst : Double (R dst) := by
  obtain ⟨s,a,_⟩ := R5ZSelfRank.ordinaryWindow
  apply (ELimit.double a limits.2).mp
  rw [ELimit.mark_iff a,R5ZSelfRank.right]
  intro e;exact (by decide : ¬0 < (ELimit.prev R5ZSelfPassBT.B₀).cols.length) e.1

theorem readZero : (read 0).val.val = start := by
  obtain ⟨s,a,e⟩ := lower
  rw [←ground] at a
  exact ((actual 0).unique (localRead 0) a) ▸ e

theorem readPositive (n : ℕ) : ∃ k w, (read (n+1)).val.val = start ++ k :: w ∧ 4 ≤ k ∧ k ≤ 51 := by
  apply digits (localRead _) _ (doubleLine _).1.2.1
  rw [←ground];exact ⟨increasing (Nat.succ_pos _),(below _).trans splitHere.2⟩
end
end R5ZSelfWindow
