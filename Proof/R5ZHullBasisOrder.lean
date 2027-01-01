import R5ZFullPairRankOuter

/-! 按两侧共有的严格次序枚举。第零层之后插入两个分歧头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun.HullBasis
open Weak (Word)
open BTBMS (Forest)
open R5ZStableScanY (line)
open R5ZStableSeeds (headB core)
open R5ZYLiftPosition (block)
open R5Z.Phys (board board_lt)

def y : ℕ → Word
  | 0 => line 0
  | 1 => block 0
  | 2 => block 1
  | k+3 => line (k+1)

def b : ℕ → Forest
  | 0 => headB 0
  | 1 => R5ZFullPairRank.headB 0 false
  | 2 => R5ZFullPairRank.headB 0 true
  | k+3 => headB (k+1)

theorem core_lt (k : ℕ) : board (core k) < board (core (k+1)) := by
  induction k with
  | zero => exact List.Lex.rel (List.Lex.cons List.Lex.nil)
  | succ k ih =>
    have step (n : ℕ) : core (n+1) = [(2,.empty),(2,.empty)] :: core n := by
      rw [core,List.replicate_succ,List.cons_append];rfl
    rw [step (k+1),step k]
    exact List.Lex.cons ih

theorem seed_lt (k : ℕ) : headB k < headB (k+1) := by
  rw [headB,headB,board_lt]
  exact List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr
    (.inr ⟨rfl,(board_lt _ _).mpr (core_lt k)⟩))))

theorem strictY : StrictMono y := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|k)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact List.Lex.cons (List.Lex.rel (Nat.lt_succ_self _))

theorem strictB : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|k)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact seed_lt (k+1)

theorem compare (i j : ℕ) : y i < y j ↔ b i < b j :=
  strictY.lt_iff_lt.trans strictB.lt_iff_lt.symm

def U (x : Word) : Prop := ∃ i, y i = x
def V (d : Forest) : Prop := ∃ i, b i = d

theorem memU (x : Word) : U x ↔ (∃ k, x = line k) ∨ x = [4,9,23] ∨ x = [4,9,24] := by
  constructor
  · rintro ⟨(_|_|_|k),rfl⟩
    · exact .inl ⟨0,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    exact .inl ⟨k+1,rfl⟩
  rintro (⟨(_|k),rfl⟩|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨k+3,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem memV (d : Forest) : V d ↔ (∃ k, d = headB k) ∨ ∃ p, d = R5ZFullPairRank.headB 0 p := by
  constructor
  · rintro ⟨(_|_|_|k),rfl⟩
    · exact .inl ⟨0,rfl⟩
    · exact .inr ⟨false,rfl⟩
    · exact .inr ⟨true,rfl⟩
    exact .inl ⟨k+1,rfl⟩
  rintro (⟨(_|k),rfl⟩|⟨(_|_),rfl⟩)
  · exact ⟨0,rfl⟩
  · exact ⟨k+3,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩
end R5Z.Cantor.Queries.LiftRun.HullBasis
