import R5ZFullPairRankOuter
/-! 在共同展开规则上直接计算两层父图。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace R5ZFullPairRank.Copy
open OneY OneY.Numeric OneY.PairPTO.Native OneY.RootGeometry

def w (p : Bool) : ZeroY.Expr := ⟨[1,3,9+p.toNat],by simp [ZeroY.Legal]⟩
def layer (p : Bool) := if p then 2 else 1
def active (p : Bool) := if p then 0 else 1

theorem root (p : Bool) : findBadRoot (w p).values (w p).legal ((w p).values.length-1) =
    some ⟨layer p,active p,1⟩ := by cases p <;> decide +kernel

theorem bad (p : Bool) : BadAt (word (w p)) (layer p) (active p) 2 1 :=
  (findBadRoot_sound _ _ _ (root p)).2

abbrev t (p : Bool) (n : ℕ) := expand (w p) n

theorem size (p : Bool) (n : ℕ) : (t p n).values.length = n+2 := by
  change (expandValues _ _ _).length = _
  rw [expandValues_of_badRoot _ _ _ (root p), reconstructedValues_length]
  change 2 + n * 1 = n+2
  omega

theorem lower (C : LowerCopy.Context) (hy : C.coordinates.y = 1)
    (hx : C.coordinates.x = 2) (hf : C.floor = 1) (hr : C.rise = 1)
    (h1 : (C.mountain.row 0).parent 1 = some 0)
    (h2 : (C.mountain.row 0).parent 2 = some 1)
    (h3 : (C.mountain.row 1).parent 2 = some 1) :
    (∀ x, C.height x = x) ∧ (∀ x r, r ≤ x → C.parent r (x+1) = some x) := by
  have l : C.coordinates.length = 1 := by rw [CopyCoordinates.Context.length,hx,hy]
  constructor
  · rintro (_|x)
    · exact TowerReconstruction.height_zero C.toRowMountain
    simpa only [hy,l,hf,hr,Nat.mul_one,Nat.add_comm] using C.height_root_copy x
  rintro (_|x) r le
  · rw [C.parent_original (by omega),show r = 0 by omega];exact h1
  have e := C.parent_encode C.coordinates.root_lt_last le_rfl x r
  simp only [C.last_inCone,true_and] at e
  rw [CopyCoordinates.Context.encode,hx,hf,hr,l,Nat.mul_one] at e
  rw [show x+1+1 = 2+x by omega,e]
  split
  · split
    · rw [h3];simp [Nat.add_comm]
    rw [show r-x = 1 by omega,h3];simp [Nat.add_comm]
  rw [show r = 0 by omega,h2,Option.map_some,CopyCoordinates.Context.parentCopy,hy,l];simp [Nat.add_comm]

variable {p : Bool} {i n x r : ℕ}

theorem triangle (l : i < layer p) :
    let M := expandedMountain (word (w p)) (bad p) i
    (∀ x, M.height x = x) ∧ (∀ x r, r ≤ x → (M.row r).parent (x+1) = some x) := by
  simp only [expandedMountain,dif_pos l]
  cases p
  · obtain rfl : i = 0 := by simp [layer] at l;exact l
    apply lower (badAtLowerContext _ (bad false) (k:=0) (by decide)) rfl rfl <;> decide +kernel
  have z : i = 0 ∨ i = 1 := by simp [layer] at l;omega
  rcases z with rfl|rfl
  · apply lower (badAtLowerContext _ (bad true) (k:=0) (by decide)) rfl rfl <;> decide +kernel
  apply lower (badAtLowerContext _ (bad true) (k:=1) (by decide)) rfl rfl <;> decide +kernel

theorem ht (l : i < layer p) (h : x < (t p n).values.length) :
    height (layers (word (t p n)) i).row x = x :=
  (expandValues_height_of_badRoot _ _ n (root p) i h).trans ((triangle l).1 x)

theorem parent (l : i < layer p) (h : x+1 < (t p n).values.length) (k : r ≤ x) :
    (rows (layers (word (t p n)) i).row r).forest.parent (x+1) = some x :=
  (expandValues_parent_of_badRoot _ _ n (root p) i r h).trans ((triangle l).2 x r k)

theorem capHeight (pos : 0 < x) (h : x < (t p n).values.length) :
    height (layers (word (t p n)) (layer p)).row x = active p := by
  refine (expandValues_height_of_badRoot _ _ n (root p) (layer p) h).trans ?_
  change (expandedMountain _ (bad p) (layer p)).height x = _
  simp only [expandedMountain, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
  change (badAtTerminalContext _ (bad p)).height x = _
  have a : height (layers (word (w p)) (layer p)).row 1 = active p := by
    cases p <;> decide +kernel
  rcases (show 1 ≤ x from pos).eq_or_lt with rfl|q
  · exact a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x from q)
  exact (by simpa only [show 2-1=1 by rfl,Nat.mul_one] using
    (badAtTerminal_seam_height _ (bad p) j).trans a)

theorem capParent (h : x+1 < (t false n).values.length) :
    (layers (word (t false n)) 1).row.forest.parent (x+1) = some x := by
  refine (expandValues_parent_of_badRoot _ _ n (root false) 1 0 h).trans ?_
  change (badAtTerminalContext _ (bad false)).parent 0 (x+1) = _
  cases x with
  | zero =>
    rw [TerminalCopy.Context.parent_original _ (by exact Nat.lt_succ_self 1)]
    decide +kernel
  | succ x =>
    have a := badAtTerminal_seam_parent_below _ (bad false) (r:=0) (by decide) x
    have b : (rows (layers (word (w false)) (layer false)).row 0).forest.parent 2 = some 1 := by decide +kernel
    rw [b,Option.map_some,show 2-1=1 by rfl,Nat.mul_one,show 2+x=x+1+1 by omega] at a
    rw [a]
    change some (1+x*1) = _
    simp [Nat.add_comm]

theorem top_eq (a : RootedRow) (h : height a.row x = 0) : a.row.value x = 1 := by
  have e := top_parent_none a.row (a.positive x)
  rw [h] at e
  exact a.rootsOne x e

theorem topValue (h : x < (t true n).values.length) :
    (layers (word (t true n)) 2).row.value x = 1 := by
  apply top_eq
  cases x with
  | zero => exact TowerReconstruction.height_zero (level (word (t true n)) 2)
  | succ x => exact capHeight (Nat.succ_pos _) h

theorem midValue (h : x < (t false n).values.length) :
    (layers (word (t false n)) 1).row.value x = x+1 := by
  let a := layers (word (t false n)) 1
  induction x with
  | zero => exact top_eq a (TowerReconstruction.height_zero (mountain a.row a.positive))
  | succ x ih =>
    have z : height a.extract.row (x+1) = 0 := by
      refine (expandValues_height_of_badRoot _ _ n (root false) 2 h).trans ?_
      rw [expandedMountain_above _ _ (by decide)]
      let C : OrdinaryCopy.Context := ⟨level (word (w false)) 2,⟨1,2,by decide⟩⟩
      change height (layers (word (w false)) 2).row (C.source0 (x+1)) = 0
      have b : C.source0 (x+1) < 2 := C.source0_bounds _
      generalize C.source0 (x+1) = j at b ⊢
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl <;> decide +kernel
    have e := top_eq a.extract z
    change (rows a.row (height a.row (x+1))).value (x+1) = 1 at e
    have b : height a.row (x+1) = 1 := capHeight (Nat.succ_pos _) h
    rw [b] at e
    change a.row.difference (x+1) = 1 at e
    have c : a.row.forest.parent (x+1) = some x := capParent h
    rw [Row.difference,c] at e
    have d : a.row.value x = x+1 := ih (by omega)
    change a.row.value (x+1) = _
    change a.row.value (x+1) - a.row.value x = 1 at e
    omega
end R5ZFullPairRank.Copy
