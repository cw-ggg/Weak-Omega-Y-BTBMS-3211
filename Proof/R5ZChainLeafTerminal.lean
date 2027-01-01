import R5ZChainLeafDrain

/-! 末数回到 21 的一条显式共尾族。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr Path)
open OmegaY.PTO (child rho)
open Ordinal
noncomputable section
local notation "B" => R5Series.board
variable {v t : GeneratedExpr} {a b n i k : ℕ}

theorem Drain.digit (r : Drain k v a t b) (c : Closed (B v) a) (p : 0 < a)
    (l : a < (B v).n) : t.val.val[b]? = v.val.val[a]? := by
  have u := r.data
  obtain ⟨d,w⟩ := r.keep c p l
  have s : Same (B v) (B t) a := (take_same _ _).symm.trans (by rw [← w];exact take_same _ _)
  obtain ⟨W,h⟩ := supply (B t) (B t).n
  have f := h.same s d.le
  have m : b < len t.val := by rw [← code_n,← R5Series.board,u.2.1];omega
  have y : a < len v.val := by rw [← code_n];exact l
  have q : fee W (col (B t) b) + 1 = t.val.val[b]'m := actual_fee (s:=t.val) (p.trans_le u.1)
    m (List.getElem?_eq_getElem m) h (by rw [u.2.1];omega)
  have z : fee W (col (B v) a) + 1 = v.val.val[a]'y := actual_fee (s:=v.val) p y
    (List.getElem?_eq_getElem y) f le_rfl
  rw [List.getElem?_eq_getElem m,List.getElem?_eq_getElem y,← q,← z,u.2.2.1]

theorem active (n i : ℕ) : Closed (B (row n (i+1))) (7+n*3) ∧
    7+n*3+1 < (B (row n (i+1))).n := by
  rw [row,Blocks.board_eq];exact ⟨closed _ _,by rw [Blocks.shape,Nat.succ_mul];omega⟩

theorem reachable (n i k : ℕ) : ∃ t b, Drain k (row n (i+1)) (7+n*3) t b :=
  finish (active _ _).1 (by have := (active n i).2;omega) (by omega) _

def terminal (n i k : ℕ) := (reachable n i k).choose

theorem end_at (n i k : ℕ) : ∃ b, Drain k (row n (i+1)) (7+n*3) (terminal n i k) b :=
  (reachable n i k).choose_spec

theorem literal (n i k : ℕ) : (terminal n i k).val.val.getLast? = some (endVal 0 n) := by
  obtain ⟨b,r⟩ := end_at n i k
  have e := r.data.2.1;rw [R5Series.board,code_n,len] at e
  rw [List.getLast?_eq_getElem?,e,Nat.add_sub_cancel,r.digit (active _ _).1 (by omega)
    (by have := (active n i).2;omega),row,← List.getElem?_take_of_lt (by omega : 7+n*3 < 8+n*3),
    Blocks.header,end_sequence]

theorem between (n i k : ℕ) : rho (row n i) < rho (terminal n i k) ∧
    rho (terminal n i k) < rho (row n (i+1)) := by
  obtain ⟨b,r⟩ := end_at n i k
  have q := r.sandwich (active _ _).1 (by omega) (active _ _).2
  have g : (B (row n i)).n < (B (row n (i+1))).n := by
    rw [row,row,Blocks.board_eq,Blocks.board_eq,Blocks.shape,Blocks.shape,Nat.succ_mul];omega
  obtain ⟨u,h⟩ := r.keep (active _ _).1 (by omega) g
  have e : (B (row n (i+1))).take (B (row n i)).n = B (row n i) := by
    rw [row,row,Blocks.board_eq,Blocks.board_eq,Blocks.B,term_n];exact term_head (Blocks.pk n) i
  rw [e] at h
  have f := wt_take (Nat.zero_le _) u
  rw [h,core,core] at f;exact ⟨f,q.2⟩

theorem steps (n k : ℕ) : StrictMono (fun i => rho (terminal n i k)) := by
  apply strictMono_nat_of_lt_succ;intro i
  exact (between n i k).2.trans (between n (i+1) k).1

theorem supremum (n : ℕ) (f : ℕ → ℕ) : (⨆ i, rho (terminal n i (f i))) = rho (left n) := by
  refine le_antisymm (Ordinal.iSup_le fun i => ((between n i _).2.trans (row_lt n _)).le) ?_
  rw [left,← Blocks.cofinal _ _ (by decide)]
  exact Ordinal.iSup_le fun i => (between n i (f i)).1.le.trans (Ordinal.le_iSup _ i)
end
end R5ZChain.HZY.Segment
