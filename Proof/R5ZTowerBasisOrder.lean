import R5ZHullBasisOrder

/-! 两段自然数。第一段放最小种子、139 和任意高的塔，第二段放其余种子。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun.TowerBasis
open Weak (Word)
open BTBMS (Forest)
open R5Z.LetterRun (entry)
open R5ZYLiftPosition (block)
open R5ZStableScanY (line)
open R5ZStableSeeds (headB)
open R5ZFullPairRank (Single row)
open R5Z.Phys (board_lt tokens)

abbrev Index := ℕ ⊕ₗ ℕ

noncomputable def towerY (k : ℕ) : Word := (entry (R5ZYLiftPosition.b (k+2))).headD []

theorem actual (k : ℕ) : Single (R5ZYLiftPosition.b (k+2)) (towerY k) ∧
    block 1 <+: towerY k := by
  obtain ⟨w,a,_,p,_⟩ := R5ZFullPairRank.diagonal k
  have e : entry (R5ZYLiftPosition.b (k+2)) = [w] := a.blocks
  rw [towerY,e,List.headD_cons]
  exact ⟨a,p⟩

theorem entry_tower (k : ℕ) : entry (R5ZYLiftPosition.b (k+2)) = [towerY k] :=
  (actual k).1.blocks

theorem zero : towerY 0 = block 1 := by
  have e : entry (R5ZYLiftPosition.b 2) = [block 1] := (R5ZYLiftPosition.actual_entry true).2.1
  exact List.singleton_inj.mp ((entry_tower 0).symm.trans e)

theorem tower_strictY : StrictMono towerY := by
  intro i j l
  have e := R5ZYLiftPosition.blocks_order (i:=i+2) (by omega) (Nat.add_lt_add_right l 2)
  rw [entry_tower,entry_tower,List.cons_lt_cons_iff] at e
  exact e.resolve_right (fun h => lt_irrefl _ h.2)

theorem row_lt (k : ℕ) : tokens (row 1 k true) < tokens (row 1 (k+1) true) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have step (n : ℕ) : row 1 (n+1) true = R5ZFullPairRank.pair 1 :: row 1 n true := by
      rw [row,List.replicate_succ,List.cons_append];rfl
    rw [step (k+1),step k]
    exact List.Lex.cons ih

theorem tower_strictB : StrictMono (fun k => R5ZFullPairRank.headB k true) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [R5ZFullPairRank.headB,board_lt]
  exact List.Lex.cons (List.Lex.rel (row_lt k))

theorem tower_belowY (k : ℕ) : towerY k < line 1 := by
  obtain ⟨v,e⟩ := (actual k).2
  rw [← e]
  exact List.Lex.cons (List.Lex.rel (by decide : 9 < 10))

theorem tower_belowB (k : ℕ) : R5ZFullPairRank.headB k true < headB 1 := by
  rw [R5ZFullPairRank.headB,headB,board_lt,row,List.replicate_succ,List.cons_append]
  apply List.Lex.cons
  apply List.Lex.rel
  apply List.Lex.rel
  apply Prod.Lex.lt_iff.mpr
  exact .inr ⟨rfl,by decide +kernel⟩

noncomputable def firstY : ℕ → Word
  | 0 => line 0
  | 1 => block 0
  | k+2 => towerY k

def firstB : ℕ → Forest
  | 0 => headB 0
  | 1 => R5ZFullPairRank.headB 0 false
  | k+2 => R5ZFullPairRank.headB k true

noncomputable def y (i : Index) : Word := (ofLex i).elim firstY fun k => line (k+1)
def b (i : Index) : Forest := (ofLex i).elim firstB fun k => headB (k+1)

theorem strict_sum {α : Type} [LinearOrder α] {f g : ℕ → α}
    (a : StrictMono f) (c : StrictMono g) (sep : ∀ k, f (k+2) < g 0) :
    StrictMono (fun i : Index => (ofLex i).elim f g) := by
  intro i j h
  change Sum.Lex (· < ·) (· < ·) (ofLex i) (ofLex j) at h
  change (ofLex i).elim f g < (ofLex j).elim f g
  generalize ofLex i = u, ofLex j = v at *
  cases h with
  | inl l => exact a l
  | inr l => exact c l
  | sep m n => exact (a (show m < m+2 by omega)).trans ((sep m).trans_le (c.monotone (Nat.zero_le n)))

theorem strictY : StrictMono y := by
  apply strict_sum (f:=firstY) (g:=fun k => line (k+1)) _ _ tower_belowY
  · apply strictMono_nat_of_lt_succ
    rintro (_|_|k)
    · decide +kernel
    · rw [firstY,firstY,zero];decide +kernel
    exact tower_strictY (Nat.lt_succ_self k)
  exact strictMono_nat_of_lt_succ fun _ => List.Lex.cons (List.Lex.rel (Nat.lt_succ_self _))

theorem strictB : StrictMono b := by
  apply strict_sum (f:=firstB) (g:=fun k => headB (k+1)) _ _ tower_belowB
  · apply strictMono_nat_of_lt_succ
    rintro (_|_|k)
    · decide +kernel
    · decide +kernel
    exact tower_strictB (Nat.lt_succ_self k)
  exact strictMono_nat_of_lt_succ fun k => HullBasis.seed_lt (k+1)

theorem compare (i j : Index) : y i < y j ↔ b i < b j :=
  strictY.lt_iff_lt.trans strictB.lt_iff_lt.symm

def U (x : Word) : Prop := ∃ i, y i = x
def V (d : Forest) : Prop := ∃ i, b i = d

theorem memU (x : Word) : U x ↔ (∃ k, x = line k) ∨ x = block 0 ∨
    ∃ k, entry (R5ZYLiftPosition.b (k+2)) = [x] := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold y
    rcases ofLex i with (_|_|k)|k
    · exact .inl ⟨0,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨k,entry_tower k⟩)
    exact .inl ⟨k+1,rfl⟩
  rintro (⟨(_|k),rfl⟩|rfl|⟨k,e⟩)
  · exact ⟨toLex (.inl 0),rfl⟩
  · exact ⟨toLex (.inr k),rfl⟩
  · exact ⟨toLex (.inl 1),rfl⟩
  exact ⟨toLex (.inl (k+2)),List.singleton_inj.mp ((entry_tower k).symm.trans e)⟩

theorem memV (d : Forest) : V d ↔ (∃ k, d = headB k) ∨ d = R5ZFullPairRank.headB 0 false ∨
    ∃ k, d = R5ZFullPairRank.headB k true := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold b
    rcases ofLex i with (_|_|k)|k
    · exact .inl ⟨0,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨k,rfl⟩)
    exact .inl ⟨k+1,rfl⟩
  rintro (⟨(_|k),rfl⟩|rfl|⟨k,rfl⟩)
  · exact ⟨toLex (.inl 0),rfl⟩
  · exact ⟨toLex (.inr k),rfl⟩
  · exact ⟨toLex (.inl 1),rfl⟩
  exact ⟨toLex (.inl (k+2)),rfl⟩
end R5Z.Cantor.Queries.LiftRun.TowerBasis
