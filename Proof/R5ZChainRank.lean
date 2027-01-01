import R5ZChainNative
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

open OmegaY.PTO (rho b omegaType child)
open R5WEqualityWindow (termRank)
open Ordinal

theorem compare (s t : GeneratedExpr) : rho s < rho t ↔ s.val.val < t.val.val := by
  rw [OmegaY.PTO.rho,OmegaY.PTO.rho,typein_lt_typein];exact (List.lt_iff_lex_lt _ _).symm

theorem seeds (d : ℕ) : b (d+1) < rho (native d) ∧ rho (native d) < b (d+2) := by
  constructor
  · apply (compare _ _).mpr
    exact (List.lt_iff_lex_lt _ _).mpr (.cons (.cons .nil))
  apply (compare _ _).mpr
  exact (List.lt_iff_lex_lt _ _).mpr (.cons (.rel (Nat.lt_succ_self _)))

theorem anchors (d : ℕ) : b (d+1) < termRank d ∧ termRank d < b (d+2) :=
  ⟨(R5HighLow.all_seeds d).trans_lt (R5TriProbe.upper_rank d),(R5HighIntegrate.seed d).2.2.1⟩

theorem interleave (d : ℕ) : termRank d < rho (native (d+1)) ∧
    rho (native d) < termRank (d+1) :=
  ⟨(anchors d).2.trans (seeds (d+1)).1,(seeds d).2.trans (anchors (d+1)).1⟩

theorem increasing : StrictMono (fun d => rho (native d)) := by
  apply strictMono_nat_of_lt_succ;intro d;exact (seeds d).2.trans (seeds (d+1)).1

theorem cofinal (s : GeneratedExpr) : ∃ d, rho s < rho (native d) := by
  have h : rho s < omegaType := typein_lt_type _ _
  rw [← R5WEqualityWindow.supremum,Ordinal.lt_iSup_iff] at h
  obtain ⟨d,v⟩ := h
  exact ⟨d+1,v.trans (interleave d).1⟩

theorem supremum : (⨆ d, rho (native d)) = omegaType := by
  rw [← R5WEqualityWindow.supremum]
  exact le_antisymm (Ordinal.iSup_le fun d => (interleave d).2.le.trans (Ordinal.le_iSup _ _))
    (Ordinal.iSup_le fun d => (interleave d).1.le.trans (Ordinal.le_iSup _ _))

abbrev branch (d n : ℕ) := child (native d) n
abbrev tilesAt (d n : ℕ) := R5Series.term (last_peak d) n

theorem board (d n : ℕ) : code (branch d n).val = tilesAt d n :=
  R5Series.native (native d) (by rw [R5Series.board,code_n];rfl) (last_peak d) n

theorem width (d n : ℕ) : len (branch d n).val = 8+n*3 := by
  rw [← code_n,board,R5Series.term_n]

theorem branch_inc (d : ℕ) : StrictMono (fun n => rho (branch d n)) := by
  apply strictMono_nat_of_lt_succ;intro n
  rw [← R5Series.core,← R5Series.core]
  unfold R5Series.board;rw [board,board]
  exact R5Series.term_inc (last_peak d) (by decide) n

theorem branch_limit (d : ℕ) : (⨆ n, rho (branch d n)) = rho (native d) := by
  rw [← R5Series.core,show R5Series.board (native d) = T d from rfl,R5Series.wt_limit (last_peak d) (by rw [T,code_n];rfl) (by decide)]
  apply congrArg iSup;funext n
  rw [← R5Series.core,R5Series.board,board]
end
end R5ZChain
