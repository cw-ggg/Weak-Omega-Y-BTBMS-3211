import R5ZFeeOuterStep
import Mathlib.SetTheory.Ordinal.FixedPoint
/-! §11.4. 共同名表例族的两枚薄词，按 ε 序数解释。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y.Names
open Charge Ordinal
open scoped Ordinal

def block (a j : ℕ) : Word := (a+1) :: List.replicate (j+1) (a+3)

theorem append_lt (w : Word) {u v : Word} (h : u < v) : w ++ u < w ++ v := by
  induction w with
  | nil => exact h
  | cons x w ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

theorem grows (m j : ℕ) : block m j < block m (j+1) := by
  have t : block m (j+1) = block m j ++ [m+3] := by
    unfold block;rw [List.replicate_succ'];rfl
  rw [t]; simpa using append_lt (block m j) (List.nil_lt_cons (m+3) [])

noncomputable section

def eps (i : ℕ) : Ordinal.{0} := deriv (fun a => ω ^ a) i

theorem fixed (i : ℕ) : ω ^ eps i = eps i := deriv_fp (isNormal_opow one_lt_omega0) _

theorem positive (i : ℕ) : 0 < eps i := (opow_pos _ omega0_pos).trans_eq (fixed i)

theorem increasing : StrictMono eps := fun _ _ h =>
  (isNormal_deriv (fun a => ω ^ a)).strictMono (Nat.cast_lt.mpr h)

/-- 唯一用到的非空旧名为 ε_j，高名从 ε_(j+1) 算起。 -/
def rates (j : ℕ) : Table Unit where
  old l := if l = [] then 0 else eps j
  leaf i := eps (j+1+i)
  zero := rfl
  positive _ n := by rw [if_neg n];exact positive _
  fixed _ := fixed _

theorem sorted (j : ℕ) : (rates j).Sorted where
  mono := fun _ _ l => increasing (by omega)
  low l := by
    change (if l = [] then 0 else eps j) < eps (j+1+0)
    split
    · exact positive _
    exact increasing (by omega)

def value (j m : ℕ) (t : Word) : Option Ordinal.{0} :=
  if t = block m j then some (eps j) else
    if t = block m (j+1) then some (eps (j+1)) else none

theorem read_value {j m : ℕ} {t : Word} {a : Ordinal.{0}} (h : value j m t = some a) :
    (t = block m j ∧ a = eps j) ∨ (t = block m (j+1) ∧ a = eps (j+1)) := by
  unfold value at h
  split at h
  · next e => exact .inl ⟨e,(Option.some.inj h).symm⟩
  split at h
  · next e => exact .inr ⟨e,(Option.some.inj h).symm⟩
  contradiction

def book (j : ℕ) : Book Unit where
  T := rates j
  sorted := sorted j
  value := value j
  mono := by
    intro m x y a b l r k
    rcases read_value l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases read_value r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (lt_irrefl _ k).elim
    · exact grows _ _
    · exact (k.not_gt (increasing (by omega))).elim
    exact (lt_irrefl _ k).elim

theorem all_packet (m j : ℕ) : packet m (block m j) = block m j := by
  simp [packet,block]

theorem change (a j : ℕ) (b : 8 < a) :
    Change (book j) initial [a,a+2] (a :: block a (j+1)) := by
  apply Change.copy
  apply Change.low (h:=0) (t:=.low []) (w:=.low []) (n:=sizeOf (Layer.tree 0 (.low []) (.low []) : Layer Unit))
  · simp [delta,hidden,advance,initial,owner_cons,show 4 < a by omega,show a-4 ≠ 1 by omega]
  · exact le_rfl
  change value j a (packet a (block a (j+1))) = some ((rates j).eval _)
  rw [all_packet,value,if_neg (grows a j).ne',if_pos rfl]
  rfl

end
end R5Z.Outer.Y.Names
