import R5ZChainHZYShared

/-! 末数 23、24 的整列平移位置和降峰后的实际跨缝边。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY
open OmegaY.Expansion.Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (rho child)
open R5Series (G minG)
open Ordinal
noncomputable section

def Z := [1,3,8,9,2,5,13,21]
def slice (n k : ℕ) (h : k ≤ 1) :=
  (between 0 n (endVal 0 n+2+k) (by omega) (by omega)).choose

theorem slice_word (n k : ℕ) (h : k ≤ 1) :
    (slice n k h).val.val = sequence 0 n ++ [endVal 0 n+2+k] :=
  (between 0 n (endVal 0 n+2+k) (by omega) (by omega)).choose_spec

def left (n : ℕ) := slice n 0 (by decide)
def right (n : ℕ) := slice n 1 le_rfl

theorem left_word (n : ℕ) : (left n).val.val = sequence 0 n ++ [23+19*n] := by
  rw [left,slice_word];change _ ++ [21+n*19+2+0] = _;rw [show 21+n*19+2+0 = 23+19*n by omega]

theorem right_word (n : ℕ) : (right n).val.val = sequence 0 n ++ [24+19*n] := by
  rw [right,slice_word];change _ ++ [21+n*19+2+1] = _;rw [show 21+n*19+2+1 = 24+19*n by omega]

theorem candidate_word (n : ℕ) : (smallNode n).val.val = (left n).val.val ++ [5,8,10] := by
  rw [small_eq,left,slice_word,candidate,Small.tailWord,bridgeWord,List.append_assoc,List.append_assoc];rfl

theorem windows (n : ℕ) : rho (branch 0 n) < rho (left n) ∧
    rho (left n) < rho (smallNode n) ∧ rho (smallNode n) < rho (right n) ∧
    rho (right n) < rho (branch 0 (n+1)) := by
  simp only [compare,candidate_word,left_word,right_word,formula,append_triple,List.append_assoc]
  refine ⟨?_,?_,List.Lex.append_left _ (.rel (by omega : 23+19*n < 24+19*n)) _,?_⟩
  · nth_rw 1 [← List.append_nil (sequence 0 n)];exact List.Lex.append_left _ .nil _
  · exact List.Lex.append_left _ (.cons .nil) _
  have f : 5+(n+1)*stride 0 = 24+19*n := by change 5+(n+1)*19 = _;omega
  rw [triple,f];exact List.Lex.append_left _ (.cons .nil) _

theorem slice_below (n k : ℕ) (h : k ≤ 1) : rho (slice n k h) < rho (native 0) := by
  apply lt_trans _ (OmegaY.PTO.child_lt (native 0) (by change [1,3,8,9,2,5,13,21,25] ≠ [];decide) (n+1))
  obtain rfl|rfl := (show k = 0 ∨ k = 1 by omega)
  · exact (windows n).2.1.trans ((windows n).2.2.1.trans (windows n).2.2.2)
  exact (windows n).2.2.2

theorem slice_limit (k : ℕ) (h : k ≤ 1) : (⨆ n, rho (slice n k h)) = rho (native 0) := by
  refine le_antisymm (Ordinal.iSup_le fun n => (slice_below _ _ h).le) ?_
  rw [← branch_limit];apply Ordinal.iSup_le;intro n
  apply le_trans _ (Ordinal.le_iSup _ n)
  rw [← not_lt,compare,slice_word,formula]
  apply not_lt_of_ge;apply le_of_lt
  nth_rw 1 [← List.append_nil (sequence 0 n)];exact List.Lex.append_left _ .nil _

theorem slice_common (n k : ℕ) (h : k ≤ 1) : Common (slice n k h) := throughout (slice_below _ _ h).le

theorem slice_fixed (n k : ℕ) (h : k ≤ 1) : R5Global.Layers.Eps.Limit (rho (slice n k h)) := by
  obtain ⟨w,e,a⟩ := RankBridge.branch_tail 0 n
  apply (RankBridge.closed (d:=0) (v:=slice n k h) (w:=w ++ [endVal 0 n+2+k])
    (by rw [slice_word,e,List.append_assoc]) _).1
  rw [List.forall_mem_append];exact ⟨a,by have := end_bound 0 n;simp;omega⟩

theorem zero_words : (branch 0 0).val.val = Z ∧ (left 0).val.val = Z ++ [23] ∧
    (right 0).val.val = Z ++ [24] ∧ (native 0).val.val = Z ++ [25] := by
  rw [formula,left_word,right_word];exact ⟨rfl,rfl,rfl,rfl⟩

theorem lvl (n k : ℕ) (h : k ≤ 1) : Leaf.Level (R5Series.board (slice n k h)) (8+n*3) k :=
  Leaf.level_desc (slice_word _ _ h) h

theorem size (n k : ℕ) (h : k ≤ 1) : (R5Series.board (slice n k h)).n = 8+n*3+1 := by
  rw [R5Series.board,code_n,len,slice_word,List.length_append,← formula];exact congrArg (·+1) (width _ _)

abbrev tiles (n k : ℕ) (h : k ≤ 1) (i : ℕ) := R5Series.term (lvl n k h).peak i

theorem physical (n k : ℕ) (h : k ≤ 1) (i : ℕ) :
    R5Series.board (child (slice n k h) i) = tiles n k h i := R5Series.native _ (size _ _ h) _ i

theorem child_length (n k : ℕ) (h : k ≤ 1) (i : ℕ) :
    (child (slice n k h) i).val.val.length = 8+n*3+i*(4+n*3) := by
  change len (child _ _).val = _;rw [← code_n,← R5Series.board,physical,tiles,R5Series.term_n,border,
    show 8+n*3-4 = 4+n*3 by omega]

theorem low_only (n i : ℕ) : Quiet (tiles n 0 (by decide) (i+1)) 4 (4+n*3) := by
  intro g j x a b c v
  have q := R5Series.first_link (lvl n 0 (by decide)).peak (n:=i) (by omega : 8+n*3 ≤ x)
    (by omega : j < 8+n*3) v a
  obtain ⟨e,r⟩ := ((lvl n 0 (by decide)).peak.right_iff a).mp q
  rcases (lvl n 0 (by decide)).all e with f|⟨_,m,rfl,l⟩
  · exact f
  obtain rfl := Nat.eq_zero_of_le_zero l;exact (lt_irrefl _ r).elim

theorem crosses (n i : ℕ) : (R5Series.board (child (right n) (i+1))) L 4 (8+n*3) := by
  rw [right,physical]
  refine take_bit.mpr ⟨?_,((R5Series.tiles _ _).start (Nat.lt_succ_self _)).mpr ?_⟩
  · unfold border;rw [Nat.succ_mul];omega
  exact (lvl n 1 le_rfl).peak.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ (by decide : 0 < 1)⟩

theorem nonquiet (n i : ℕ) : ¬ Quiet (R5Series.board (child (right n) (i+1))) 4 (4+n*3) := by
  intro h;exact GL.ne' (h le_rfl (by omega) (by omega) (crosses n i))
end
end R5ZChain.HZY
