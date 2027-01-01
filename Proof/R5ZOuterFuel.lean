import R5ZOuterFuelHeads
import R5ZTipDepth

namespace R5ZOuterFuel
open R5Z.Cantor.Queries R5ZTipDepth
open LiftRun (yRun bRun)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)

/-- 逐输入最终相等。极限失败时每个预算都失败。 -/
theorem Approximates.stable {α β : Type} {g : ℕ → α → Option β} {f : α → Option β}
    (a : Approximates g f) (x : α) : ∃ n, ∀ m ≥ n, g m x = f x := by
  cases e : f x with
  | none =>
    refine ⟨0,fun m _ => ?_⟩
    cases k : g m x with
    | none => rfl
    | some y => exact absurd ((a.graph x y).mpr ⟨m,k⟩) (by simp [e])
  | some y =>
    obtain ⟨n,u⟩ := (a.graph x y).mp e
    exact ⟨n,fun m l => a.grow n m l x y u⟩

theorem run_limit {α β : Type} (A : LiftRun α) (D : LiftRun β) (P : Machine α β) :
    Approximates (run A D P) (limit A D P) :=
  ⟨fun _ _ => success,fun _ _ l _ _ => grow l⟩

namespace Native
variable (p : Port Word) (q : Port Forest)

def runY (n : ℕ) : Heads.Forward := Heads.fromY (run yRun bRun (forward p q) n)

def runBT (n : ℕ) : Heads.Backward :=
  Heads.fromBT (run yRun bRun (forward p q) n) (run bRun yRun (backward q p) n)

theorem approxY : Approximates (runY p q) (Heads.fromY (limit yRun bRun (forward p q))) :=
  fromY (run_limit _ _ _)

theorem approxBT : Approximates (runBT p q)
    (Heads.fromBT (limit yRun bRun (forward p q)) (limit bRun yRun (backward q p))) :=
  fromBT (run_limit _ _ _) (run_limit _ _ _)

theorem growY {n m : ℕ} (l : n ≤ m) {x : Word} {y : Forest} (e : runY p q n x = some y) :
    runY p q m x = some y := (approxY p q).grow n m l x y e

theorem growBT {n m : ℕ} (l : n ≤ m) {x : Word} {y : Forest} (e : runBT p q n y = some x) :
    runBT p q m y = some x := (approxBT p q).grow n m l y x e

variable {p q} (laws : Heads.Laws (limit yRun bRun (forward p q)) (limit bRun yRun (backward q p)))
include laws

theorem graphY (x : Word) (y : Forest) :
    (∃ n, runY p q n x = some y) ↔ EqualRank x y :=
  R5ZOuterFuel.graphY (run_limit _ _ _) laws x y

theorem graphBT (y : Forest) (x : Word) :
    (∃ n, runBT p q n y = some x) ↔ EqualRank x y :=
  R5ZOuterFuel.graphBT (run_limit _ _ _) (run_limit _ _ _) laws y x

theorem both (x : Word) (y : Forest) :
    (∃ n, runY p q n x = some y ∧ runBT p q n y = some x) ↔ EqualRank x y :=
  R5ZOuterFuel.both (run_limit _ _ _) (run_limit _ _ _) laws x y

theorem eventuallyBoth (x : Word) (y : Forest) :
    (∃ n, ∀ m ≥ n, runY p q m x = some y ∧ runBT p q m y = some x) ↔ EqualRank x y := by
  constructor
  · rintro ⟨n,e⟩
    exact (both laws x y).mp ⟨n,e n le_rfl⟩
  intro r
  obtain ⟨n,u,v⟩ := (both laws x y).mpr r
  exact ⟨n,fun _ l => ⟨growY p q l u,growBT p q l v⟩⟩

end Native
end R5ZOuterFuel
