import R5ZHistEntryLast
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

/-- 每层一棵给父的非裸叶，再一列给同父的整笔裸串。只定义性质。 -/
def Blocks (x n k : ℕ) (R : Stack) : Prop :=
  (List.replicate k ()).foldr (fun _ (f : ℕ → ℕ → Stack → Prop) y i T =>
    ∃ U, T = [(y,forest [bar (y+1) 1])] :: bar y (i+3) :: U ∧ f (y+2) (i+1) U)
    (fun _ _ T => T = []) x n R

theorem blocks_zero : Blocks x n 0 R ↔ R = [] := Iff.rfl

theorem blocks_step : Blocks x n (k+1) R ↔ ∃ T,
    R = [(x,forest [bar (x+1) 1])] :: bar x (n+3) :: T ∧ Blocks (x+2) (n+1) k T := by
  unfold Blocks;rw [List.replicate_succ,List.foldr_cons]

theorem existsBlocks (x n k : ℕ) : ∃ R, Blocks x n k R := by
  induction k generalizing x n with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨R,h⟩ := ih (x+2) (n+1)
    exact ⟨_,blocks_step.mpr ⟨R,rfl,h⟩⟩

theorem Blocks.unique (h : Blocks x n k R) (u : Blocks x n k T) : R = T := by
  induction k generalizing x n R T with
  | zero => exact (blocks_zero.mp h).trans (blocks_zero.mp u).symm
  | succ k ih =>
    obtain ⟨_,rfl,h0⟩ := blocks_step.mp h
    obtain ⟨_,rfl,u0⟩ := blocks_step.mp u
    rw [ih h0 u0]

theorem movedBar (l : w ≤ x) (d n : ℕ) : move w d (bar x n) = bar (x+d) n := by
  simp only [move,bar,mapCol_eq_map,List.map_replicate,shiftVal,if_pos l];rfl

theorem movedLeaf (l : w ≤ x) (d : ℕ) : move w d [(x,forest [bar (x+1) 1])] =
    [(x+d,forest [bar (x+d+1) 1])] := by
  change [(shiftVal w d x,forest [move w d (bar (x+1) 1)])] = _
  rw [shiftVal,if_pos l,movedBar (l.trans (Nat.le_succ _)),Nat.add_right_comm x 1 d]

theorem Blocks.map (h : Blocks x n k R) (lo : w ≤ x) (d : ℕ) :
    Blocks (x+d) n k (R.map (move w d)) := by
  induction k generalizing x n R with
  | zero => rw [blocks_zero.mp h];rfl
  | succ k ih =>
    obtain ⟨T,rfl,h0⟩ := blocks_step.mp h
    rw [List.map_cons,List.map_cons,movedLeaf lo,movedBar lo]
    apply blocks_step.mpr
    exact ⟨_,rfl,by rw [Nat.add_right_comm x d 2];exact ih h0 (by omega)⟩

theorem Blocks.lift (h : Blocks x n k R) (u : Blocks (x+d) n k T) (l : w ≤ x) :
    shift w d (forest R) = forest T := by rw [Phys.shift_cols,(h.map l d).unique u]

theorem leafCharge (x : ℕ) : charge x (priceRow (x+1) [(x,forest [bar (x+1) 1])]) =
    [relKey 1 (forest [bar 1 1])] := by
  simp [charge,priceRow,amount,keys,nu,relKey,bar,Tree.empty,Tree.map,Tree.mapCols,Tree.mapCol]

theorem leafBig (n : ℕ) : fee (n+1) < [relKey 1 (forest [bar 1 1])] :=
  List.Lex.rel (show (Tree.empty : Key) < relKey 1 (forest [bar 1 1]) by decide)
end R5Z.HistEntry
