import R5ZEvenFamilyRows
import R5ZEvenYNested
set_option autoImplicit false
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5Z.LetterRun
open R5ZEvenY (host childOf startCells extendedTable)
open OmegaY.Normalization.Scale Table

def head (n : ℕ) : Y := 4 :: 8 :: 13 :: 20 :: List.replicate n 28

def high (k : ℕ) : Line := startCells ++ [some secondRow,some secondRow] ++ List.replicate k none

def grid (n : ℕ) : Grid := extendedTable false ++ (List.range n).map high

def trees (n : ℕ) : List YTree := [host [] [childOf (R5ZEvenFamily.original n)]]

theorem first : grid 0 = extendedTable false ∧ grid 1 = extendedTable true ∧
    head 0 = R5ZEvenY.extended false ∧ head 1 = R5ZEvenY.extended true := ⟨rfl,rfl,rfl,rfl⟩
end R5ZNestGrid
