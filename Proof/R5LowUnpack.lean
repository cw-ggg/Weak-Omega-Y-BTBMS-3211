import R5LowCut

/-! Recover a zero-based forest from the snoc representation. The fuel bound is the length
of the existing prefix code in TBMSY.Wire. Each recursive edge consumes a constructor. -/
set_option autoImplicit false
namespace R5Low
open TBMS.Native (Expr Column)
open R4Validity (enc col Col Cell)

namespace Unpacking
abbrev Stage := (Expr → BTBMS.Forest) × (Column → Col)

def step (f : Stage) : Stage :=
  (fun x => match x with
   | .nil => .empty
   | .snoc p c => .node ((f.1 p).cols ++ [f.2 c]),
   fun c => match c with
   | .nil => []
   | .snoc d i p => f.2 d ++ [(i-1,f.1 p)])

def run (n : ℕ) := step^[n] ((fun _ => .empty),(fun _ => []))

theorem succ (n : ℕ) : run (n+1) = step (run n) := Function.iterate_succ_apply' _ _ _

open TBMSY.Wire (expr)
open scoped Function

theorem stable (n k : ℕ) :
    (∀ x, (expr x).length ≤ n → (run n).1 x = (run (n+k)).1 x) ∧
    (∀ c, (TBMSY.Wire.col c).length ≤ n → (run n).2 c = (run (n+k)).2 c) := by
  induction n with
  | zero => constructor <;> intro x h <;> cases x <;> simp [expr,TBMSY.Wire.col] at h
  | succ n ih =>
    rw [Nat.succ_add,succ,succ (n+k)]
    constructor
    · rintro (_|⟨p,c⟩) h
      · rfl
      simp only [expr,List.length_cons,List.length_append] at h
      simp only [step,ih.1 p (by omega),ih.2 c (by omega)]
    · rintro (_|⟨d,i,p⟩) h
      · rfl
      simp only [TBMSY.Wire.col,List.length_cons,List.length_append] at h
      simp only [step,ih.1 p (by omega),ih.2 d (by omega)]

end Unpacking
open Unpacking
open TBMSY.Wire (expr)

def unpack (x : Expr) := (Unpacking.run (expr x).length).1 x
def unpackCol (c : Column) := (Unpacking.run (TBMSY.Wire.col c).length).2 c

theorem unpack_nil : unpack .nil = .empty := by rw [unpack,expr,List.length_cons,succ];rfl

theorem unpackCol_nil : unpackCol .nil = [] := by
  rw [unpackCol,TBMSY.Wire.col,List.length_cons,succ];rfl

theorem unpack_snoc (p : Expr) (c : Column) :
    unpack (p.snoc c) = .node ((unpack p).cols ++ [unpackCol c]) := by
  rw [unpack,expr,List.length_cons,List.length_append,succ]
  let a := (expr p).length
  let b := (TBMSY.Wire.col c).length
  have e := (stable a b).1 p le_rfl
  have t := (stable b a).2 c le_rfl
  rw [Nat.add_comm b a] at t
  dsimp [a,b] at e t
  simp only [step,unpack,unpackCol,←e,←t]

theorem unpackCol_snoc (c : Column) (i : ℕ) (p : Expr) :
    unpackCol (c.snoc i p) = unpackCol c ++ [(i-1,unpack p)] := by
  rw [unpackCol,TBMSY.Wire.col,List.length_cons,List.length_append,succ]
  let a := (expr p).length
  let b := (TBMSY.Wire.col c).length
  have e := (stable a b).1 p le_rfl
  have t := (stable b a).2 c le_rfl
  rw [Nat.add_comm a b] at e
  dsimp [a,b] at e t
  simp only [step,unpack,unpackCol,←e,←t]

theorem recover (x : BTBMS.Forest) : unpack (enc x) = x := by
  apply BTBMS.Tree.rec (motive_1:=fun y => unpack (enc y) = y)
    (motive_2:=fun cs => ∀ a : List Col,
      unpack (enc (.node (a ++ cs))) = .node ((unpack (enc (.node a))).cols ++ cs))
    (motive_3:=fun c => ∀ a : Col, unpackCol (col (a ++ c)) = unpackCol (col a) ++ c)
    (motive_4:=fun z => unpack (enc z.2) = z.2) _ _ _ _ _ _ x
  · intro cs h
    have r := h []
    rw [List.nil_append,show unpack (enc (.node [])) = .empty by rw [R4Validity.enc_node];exact unpack_nil] at r
    exact r
  · intro a;rw [List.append_nil,List.append_nil];cases unpack (enc (.node a));rfl
  · intro c cs h t a
    have e : unpackCol (col c) = c := h []
    rw [← List.singleton_append,← List.append_assoc,t,R4Validity.enc_snoc,unpack_snoc,e]
    change _ = BTBMS.Tree.node (_ ++ ([c] ++ cs))
    rw [← List.append_assoc];rfl
  · intro a;rw [List.append_nil,List.append_nil]
  · rintro ⟨i,b⟩ c h t a
    change unpack (enc b) = b at h
    rw [← List.singleton_append,← List.append_assoc,t,R4Validity.col_snoc,unpackCol_snoc,h,Nat.add_sub_cancel,List.append_assoc]
  · exact fun _ _ h => h
end R5Low
