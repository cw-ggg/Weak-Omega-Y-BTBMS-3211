import R5ZOuterFuelQueries

namespace R5ZOuterFuel
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward)
open R5Translator (EqualRank)

variable {g : ℕ → Forward} {h : ℕ → Backward} {f : Forward} {j : Backward}

theorem fromY (a : Approximates g f) :
    Approximates (fun n => Heads.fromY (g n)) (Heads.fromY f) := by
  have l : Blocks (fun n => Heads.letterY (g n)) (Heads.letterY f) :=
    (alphabet a yFace bFace).letter Site.ySite Site.bSite
  apply pointwise
  intro x
  unfold Heads.fromY checkY
  by_cases v : Weak.valid x = true
  · simp only [if_pos v]
    exact (l.value weak Codec.words Codec.forests R5ZSupportBT.joinLetters).atInput x
  · simp only [if_neg v]
    exact constant none

theorem candidate (b : Approximates h j) :
    Approximates (fun n => towardY (Heads.letterB (h n))) (towardY (Heads.letterB j)) :=
  ((alphabet b bFace yFace).letter Site.bSite Site.ySite).value ordinary
    Codec.forests Codec.words R5Z.YRestore.restoreY

/-- 反向必须在同一预算下通过正向逐字复查。 -/
theorem fromBT (a : Approximates g f) (b : Approximates h j) :
    Approximates (fun n => Heads.fromBT (g n) (h n)) (Heads.fromBT f j) where
  graph y x := by
    constructor
    · intro e
      obtain ⟨r,s⟩ := checked.mp e
      obtain ⟨i,u⟩ := ((candidate b).graph y x).mp r
      obtain ⟨k,v⟩ := ((fromY a).graph x y).mp s
      exact ⟨max i k,checked.mpr ⟨(candidate b).grow _ _ (le_max_left _ _) y x u,
        (fromY a).grow _ _ (le_max_right _ _) x y v⟩⟩
    · rintro ⟨n,e⟩
      obtain ⟨r,s⟩ := checked.mp e
      exact checked.mpr ⟨((candidate b).graph y x).mpr ⟨n,r⟩,((fromY a).graph x y).mpr ⟨n,s⟩⟩
  grow n m l y x e := by
    obtain ⟨r,s⟩ := checked.mp e
    exact checked.mpr ⟨(candidate b).grow n m l y x r,(fromY a).grow n m l x y s⟩

/-- 固定预算时，反向成功已经包含同预算的正向成功。 -/
theorem rechecked (u : Forward) (v : Backward) {x : Word} {y : Forest}
    (e : Heads.fromBT u v y = some x) : Heads.fromY u x = some y := (checked.mp e).2

variable (a : Approximates g f) (b : Approximates h j) (p : Heads.Laws f j)
include a p

theorem graphY (x : Word) (y : Forest) :
    (∃ n, Heads.fromY (g n) x = some y) ↔ EqualRank x y :=
  ((fromY a).graph x y).symm.trans (p.graphY x y)

include b

theorem graphBT (y : Forest) (x : Word) :
    (∃ n, Heads.fromBT (g n) (h n) y = some x) ↔ EqualRank x y :=
  ((fromBT a b).graph y x).symm.trans (p.graphBT y x)

theorem both (x : Word) (y : Forest) :
    (∃ n, Heads.fromY (g n) x = some y ∧ Heads.fromBT (g n) (h n) y = some x) ↔
      EqualRank x y := by
  refine ⟨fun ⟨n,_,e⟩ => (graphBT a b p y x).mp ⟨n,e⟩,fun r => ?_⟩
  obtain ⟨n,e⟩ := (graphBT a b p y x).mpr r
  exact ⟨n,rechecked _ _ e,e⟩

end R5ZOuterFuel
