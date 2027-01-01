import R5ZStableBTPhysical
import R5ZHistGrowthMain

/-! 二号种子的一列展开在原名表上给出真实的稳定实头。 -/
set_option maxHeartbeats 1600000
namespace R5ZStableInflate
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.PhysBT R5Z.HistGrowth R5Z.HistStart.Bare
open R5ZStableBT R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZRaiseDescBT R5ZRaisedBT
open R5WReselectReview (Cut)
open R5WEqualityWindow (term earlier)
open R5ZRenameBT (FiniteLeaves)

abbrev original (k : ℕ) := forest [[],bar 0 (k+3)]
abbrev letter (k : ℕ) := forest [doubleRoot,bar 1 (k+3)]

theorem original_native (k : ℕ) : Native (original k) := by
  have h : original k < (term 0).val := by
    rw [R5WEqualityWindow.forest,board_lt]
    exact List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr
      (.inr ⟨rfl, Forest.empty_lt (by simp [Tree.empty])⟩))))
  exact ⟨⟨⟨_,bare_std (k+2)⟩,h.trans (earlier 0)⟩,rfl⟩

theorem encoded (k : ℕ) : encodeHead (original k) = letter k := by
  simp only [encodeHead,letter,Tree.cols,List.tail_cons,List.map_cons,List.map_nil,
    treeMapCol_eq_map,bar,List.map_replicate];rfl

theorem decoded (k : ℕ) : decodeHead (letter k) = original k := by
  rw [← encoded];exact decode_encode rfl

theorem original_shape (k : ℕ) : Strong (original k) ∧ doubleRoot ∉ (original k).cols := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [R4Validity.columns];rfl
  · rw [R4Validity.columns,← List.map_tail];simp [Tree.cols];intro e
    have h := (R4Validity.col_nil _).mp e.symm
    simp [bar] at h
  · simp [Tree.cols,lowRoot,bar,List.replicate_succ]
  simp [Tree.cols,doubleRoot,lowRoot,bar,List.replicate_succ]

theorem fixed (k : ℕ) : ¬ Fix [bar 1 (k+3)] := by
  intro t
  cases t with
  | atTip e => simp [bar,List.replicate_succ] at e
  | inner e g a =>
    simp only [List.getLast?_singleton,Option.some.injEq] at e
    rw [← e] at g
    rw [bar,List.getLast?_replicate,if_neg (by omega)] at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
    cases a with
    | atTip h | inner h => contradiction

theorem letter_stable (k : ℕ) : R5ZStableBT.stable (letter k) = true := by
  rw [R5ZStableBT.stable_iff]
  refine ⟨by simp [Tree.cols],?_,fixed k,?_⟩
  · simp [Tree.cols,twice,bar,List.replicate_succ]
  rw [← encoded];exact clear_succ _

theorem real (k : ℕ) : RealHead (letter k) := by
  obtain ⟨x,w⟩ := original_native k
  have eq : lift (original k) = letter k := by
    rw [← encoded];exact lift_same (by rw [encoded];exact R5ZStableBT.stable_iff.mp (letter_stable k))
  obtain ⟨s,n⟩ := original_shape k
  rw [w] at s n eq
  refine ⟨⟨eq ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,n,eq.symm⟩⟩,?_,?_⟩
  · simp [Tree.cols,bare,bar,List.replicate_succ]
  simp [Tree.cols,R5ZZoneBTRun.pair,bare,lowRoot,bar,List.replicate_succ]

theorem no_names (k : ℕ) : names (letter k) = [] := by
  rw [names_eq (cs:=[bar 1 (k+3)]) rfl,unfold_scan]
  change (bar 1 (k+3)).flatMap (fun e => scan 3 e.2.cols) ++ scan 3 [] = []
  have e : scan 3 [] = [] := by rw [unfold_scan];rfl
  rw [e,List.append_nil,List.flatMap_eq_nil_iff]
  intro a m;rw [(List.mem_replicate.mp m).2];exact e

theorem finite (k : ℕ) : FiniteLeaves (letter k) := by
  intro a m
  obtain ⟨v,m,_⟩ := mem_atoms.mp m
  rw [no_names] at m;contradiction

end R5ZStableInflate
