import OrdinalBridge.KMore.KSecondFamily

/-! Full restarts for the source audit's examples. Each path index is a Nat. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace KCheck.UnderK.Second
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

private def zeros (k : Nat) := List.replicate k 0

/-- After the first 0, read back the single-height predecessors and U. -/
def readBack (n : Nat) : List Nat :=
  [0] ++ (List.range (n+2)).flatMap (fun j => 1 :: zeros (2*j+1))

def toFirst (n : Nat) : List Nat := readBack n ++
  (1 :: zeros (2*n+4)) ++ (1 :: zeros (2*n+5)) ++ (1 :: zeros (2*n+6)) ++ (1 :: zeros (2*n+5))

def toLast (n : Nat) : List Nat :=
  zeros (2*n+2) ++ (2 :: zeros 5) ++ (2 :: zeros (4*n+17)) ++ (2 :: zeros (4*n+18)) ++
  [2,1,1,1,2,0,0,1,0,0,1,0,0,0,1,0,0,0,0] ++ (1 :: zeros (2*n+10)) ++
  (1 :: zeros (2*n+11)) ++ (1 :: zeros 4)

def restartPath (n : Nat) := Seed.S₂.path ++ [1,1,n+1] ++ toFirst n ++ [2] ++ toLast n ++ [2]

theorem pathLength (n : Nat) : (restartPath n).length = n*n + 27*n + 503 := by
  have size (k : Nat) : ((List.range k).flatMap (fun j => 1 :: zeros (2*j+1))).length =
      k*k + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
        zeros, List.length_replicate, Nat.succ_mul, Nat.mul_succ]
      omega
  have base : Seed.S₂.path.length = 375 := checkS₂.length
  simp only [restartPath, toFirst, toLast, readBack, List.length_append, base, size]
  simp only [
    List.length_cons, List.length_nil, zeros, List.length_replicate, Nat.add_mul, Nat.mul_add]
  omega

theorem assemble (n : Nat)
    (a : walk (block (n+1)) (toFirst n) = some (firstControl n))
    (b : walk (pair n) (toLast n) = some (lastControl n)) :
    walk (limitChild 3) (restartPath n) = some (restart n) := by
  have f : walk (firstControl n) [2] = some (pair n) := by
    rw [walk, if_neg (by simp [firstControl]), firstStep, Option.bind_some, walk]
  have g : walk (lastControl n) [2] = some (restart n) := by
    rw [walk, if_neg (by simp [lastControl]), finalStep, Option.bind_some, walk]
  exact appendWalk (appendWalk (appendWalk (appendWalk (blockPath (n+1)) a) f) b) g

theorem restart6 : walk (limitChild 3) (restartPath 6) = some (restart 6) := by
  apply assemble <;> decide +kernel

theorem restart16 : walk (limitChild 3) (restartPath 16) = some (restart 16) := by
  apply assemble <;> decide +kernel

theorem restart18 : walk (limitChild 3) (restartPath 18) = some (restart 18) := by
  apply assemble <;> decide +kernel

theorem examples : Generated (restart 6) ∧ Generated (restart 16) ∧ Generated (restart 18) :=
  ⟨⟨3, walk_path restart6⟩, ⟨3, walk_path restart16⟩, ⟨3, walk_path restart18⟩⟩

#print axioms pathLength
#print axioms assemble
#print axioms restart6
#print axioms restart16
#print axioms restart18
#print axioms examples
end KCheck.UnderK.Second
