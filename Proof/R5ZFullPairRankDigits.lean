import R5ZFullPairRankCopy
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullPairRank.Copy
open OneY OneY.Numeric OneY.PairPTO.Native OneY.RootGeometry
open R5ZYLiftPosition (point point_word sourceAt)
variable {p : Bool} {i n k x r : ℕ}

theorem recover (l : i < layer p) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (base : ∀ x, x < (t p n).values.length →
      m * (layers (word (t p n)) (i+1)).row.value x = f x x)
    (step : ∀ x r, r ≤ x → f (x+1) (r+1) + f x r = f (x+1) r)
    (h : x < (t p n).values.length) (le : r ≤ x) :
    m * (rows (layers (word (t p n)) i).row r).value x = f x r := by
  let a := (layers (word (t p n)) i).row
  induction x using Nat.strongRecOn generalizing r with
  | ind x outer =>
    induction le using Nat.decreasingInduction with
    | self =>
      have v := base x h
      change m * (rows a (height a x)).value x = _ at v
      rw [show height a x = x from ht l h] at v;exact v
    | of_succ r le ih =>
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      have v : (rows a r).forest.parent (y+1) = some y := parent l h (by omega)
      have g := (rows a r).parent_values v
      change m * (rows a r).difference (y+1) = _ at ih
      rw [Row.difference,v] at ih
      change m * ((rows a r).value (y+1) - (rows a r).value y) = _ at ih
      change m * (rows a r).value (y+1) = _
      rw [←Nat.sub_add_cancel g.2.le,Nat.mul_add,ih,outer y (by omega) (by omega) (by omega),step y r (by omega)]

theorem geom (l : i < layer p)
    (u : ∀ z, z < (t p n).values.length → (layers (word (t p n)) (i+1)).row.value z = k^z)
    (h : x < (t p n).values.length) : (layers (word (t p n)) i).row.value x = (k+1)^x := by
  have e := recover (n:=n) l 1 (fun x r => (k+1)^(x-r)*k^r)
    (by intro x m;simp [u x m]) (by
      intro y r j
      rw [Nat.succ_sub_succ_eq_sub,show y+1-r = y-r+1 by omega,pow_succ,pow_succ,
        Nat.mul_add _ k 1,Nat.mul_one,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm k]) h (Nat.zero_le _)
  simpa [rows] using e

def digit (p : Bool) (j : ℕ) : ℕ := if p then 3^j else ((j+2)*2^j)/2

def series (p : Bool) (n : ℕ) := (List.range (n+2)).map (digit p)

theorem numbers (p : Bool) (n : ℕ) : (t p n).values = series p n := by
  unfold series
  apply List.ext_getElem
  · simp [size]
  intro j h _
  rw [List.getElem_map,List.getElem_range]
  have a : (layers (word (t p n)) 0).row.value j = (t p n).values[j] := by
    change (t p n).values[j]?.getD 1 = _
    rw [List.getElem?_eq_getElem h];rfl
  rw [←a];cases p
  · have e := recover (n:=n) (p:=false) (i:=0) (by decide) 2 (fun x r => (x+r+2)*2^(x-r))
      (by intro x m;rw [midValue m,Nat.sub_self,pow_zero,Nat.mul_one];omega)
      (by intro y r j;rw [Nat.succ_sub_succ_eq_sub,show y+1-r=y-r+1 by omega,pow_succ,
          ←Nat.add_mul,Nat.mul_comm _ 2,←Nat.mul_assoc];congr 1;omega) h (Nat.zero_le _)
    change 2 * (layers (word (t false n)) 0).row.value j = (j+0+2)*2^(j-0) at e
    simp only [Nat.add_zero,Nat.sub_zero] at e
    change _ = (j+2)*2^j/2
    rw [←e,Nat.mul_div_cancel_left _ (by decide)]
  exact geom (k:=2) (by decide) (fun _ m => geom (k:=1) (by decide)
    (fun _ v => by rw [topValue v,one_pow]) m) h

theorem weak (p : Bool) (n : ℕ) : (OmegaY.PTO.child (point p) n).val.val = series p n := by
  have s := (OmegaY.Normalization.Bridge.small_standard _ (point p).property).mpr (by
    change (point p).val.val < [1,4];rw [point_word];cases p <;> decide)
  have h := OmegaY.Normalization.Low.low_shared _ s _ (.refl _) n
  rw [show OmegaY.Normalization.Bridge.read (point p).val = w p from ZeroY.Expr.ext (point_word p)] at h
  exact h.trans (numbers p n)
end R5ZFullPairRank.Copy
