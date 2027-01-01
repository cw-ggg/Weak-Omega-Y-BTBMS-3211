import R5ZSelfWriteYFill
import R5ZYRestore
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization.Scale.Machine hiding decode
open R5Z.LetterRun R5Z.StrongRun
open R5Z.Fee.Pieces.Forest.Relative.Cert (test bit verified symbol inside check)

def cells (g : Grid) (i : ℕ) := if i < g.length then ((restore g).cols i).reverse else []

def Valid (g : Grid) : Prop := (List.range g.length).all (test (cells g) g.length) = true ∧
    rows (restore g) = g

theorem represent {g : Grid} (h : Valid g) : ∃ s : Expr, s.val = decode g ∧
    (code s).bit = bit (cells g) ∧ (code s).n = g.length ∧ rows (quickInput s) = g := by
  have a : ∀ j, test (cells g) g.length j := by
    intro j
    by_cases l : j < g.length
    · exact List.all_eq_true.mp h.1 j (List.mem_range.mpr l)
    simp [test,Fee.Pieces.Forest.Relative.Cert.domTest,cells,l]
  obtain ⟨T,t,b,o⟩ := verified a
  obtain ⟨s,rfl⟩ := o.represent
  have r : Records (code s) (restore g) := by
    refine ⟨b.symm,?_⟩
    intro j l i k
    rw [t];simp [Fee.Pieces.Forest.Relative.Cert.bit,cells,show j < g.length from l.trans_eq b]
  refine ⟨s,?_,t,b,(R5ZYLiftPosition.row_unique (quickInput_ok s) r).trans h.2⟩
  exact (decode_rows r).symm.trans (congrArg decode h.2)

def Returns (g : Grid) (r : ℕ) :=
  (∀ j ∈ List.range g.length, (symbol (cells g) j).Pairwise (· > ·)) ∧ check (cells g) g.length r = true

theorem permitted {g : Grid} {r : ℕ} (h : Valid g) (k : Returns g r) :
    ∃ s : Expr, s.val = decode g ∧ rows (quickInput s) = g ∧ Local (code s) r := by
  obtain ⟨s,e,b,l,a⟩ := represent h
  exact ⟨s,e,a,inside b l (code_order s) (by simpa using k.1) k.2⟩

def strongGrid : Grid :=
  let a := [some ground,some (bare 1 1)]
  let b := a ++ [some (bare 2 0),some ground]
  [[],[some ground],a,a ++ [some (bare 2 1)],b,b ++ [some (bare 4 0)]]

def predGrid : Grid := strongGrid.take 5 ++ [(strongGrid[4]?.getD []) ++ [some (bare 2 0)]]

def sourceWord : Y := [1,2,5,15,24,51]

theorem actual : Valid table ∧ Returns table 2 := by unfold Valid Returns; decide +kernel
theorem strong_valid : Valid strongGrid ∧ Returns strongGrid 1 := by unfold Valid Returns; decide +kernel
theorem pred_valid : Valid predGrid := by unfold Valid; decide +kernel
theorem digits_strong : decode strongGrid = sourceWord := by rw [digits_eq]; decide +kernel
theorem digits_pred : decode predGrid = [1,2,5,15,24,50] := by rw [digits_eq]; decide +kernel
end R5ZSelfWriteY
