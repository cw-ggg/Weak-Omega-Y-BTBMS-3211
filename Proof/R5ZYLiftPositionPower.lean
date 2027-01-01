import R5ZYLiftPositionNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZYLiftPosition
open OneY OneY.Numeric OneY.PairPTO.Native

/-- 提取后的父必须出自几何伪父链。这个筛选在求坏根之前已经完成。 -/
theorem inherited (a : RootedRow) (c p : ℕ) :
    a.extract.row.forest.parent c = some p ↔
      let f := Pseudo.forest (mountain a.row a.positive)
      f.Ancestor p c ∧ topValue a.row p < topValue a.row c ∧
      ∀ q, f.Ancestor q c → topValue a.row q < topValue a.row c → q ≤ p := by
  have e := restrictedParent_some_iff (Pseudo.forest (mountain a.row a.positive)) (topValue a.row) c p
  refine e.trans ?_
  dsimp only
  constructor
  · rintro ⟨h,_,t,m⟩
    exact ⟨ParentForest.ancestor_of_zeroY h,t,
      fun q k => m q (ParentForest.ancestor_to_zeroY k) (topValue_pos _ (a.positive q))⟩
  rintro ⟨h,t,m⟩
  exact ⟨ParentForest.ancestor_to_zeroY h,topValue_pos _ (a.positive p),t,
    fun q k _ => m q (ParentForest.ancestor_of_zeroY k)⟩

/-- 从上层的幂次逐行回填。本层第 r 行第 x 列以 r+t=x 编号。 -/
theorem triangular {s n i k : ℕ} (hi : i < s)
    (top : ∀ x ≤ n, (layers (word (power s n)) (i+1)).row.value x = k^x)
    (x r : ℕ) (hx : x ≤ n) (hr : r ≤ x) :
    (rows (layers (word (power s n)) i).row r).value x = (k+1)^(x-r) * k^r := by
  let u := (layers (word (power s n)) i).row
  induction x using Nat.strongRecOn generalizing r with
  | ind x outer =>
    induction hr using Nat.decreasingInduction with
    | self =>
      have t := top x hx
      change (rows u (height u x)).value x = _ at t
      have h : height u x = x := power_height hi hx
      rw [h] at t
      simpa using t
    | of_succ r le ih =>
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      have l : r ≤ y := by omega
      have p : (rows u r).forest.parent (y+1) = some y := power_parent hi hx l
      have v := (rows u r).parent_values p
      have e := outer y (by omega) r (by omega) l
      change (rows u r).difference (y+1) = _ at ih
      rw [Row.difference,p] at ih
      change (rows u r).value (y+1) - (rows u r).value y = _ at ih
      change (rows u r).value y = _ at e
      change (rows u r).value (y+1) = _
      rw [←Nat.sub_add_cancel v.2.le,ih,e,Nat.succ_sub_succ_eq_sub,
        show y+1-r = y-r+1 by omega,pow_succ,pow_succ]
      rw [Nat.mul_add _ k 1,Nat.mul_one,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm k]

theorem layer_value (s n i : ℕ) (hi : i ≤ s) (x : ℕ) (hx : x ≤ n) :
    (layers (word (power s n)) i).row.value x = (s-i+1)^x := by
  induction hi using Nat.decreasingInduction generalizing x with
  | self =>
    let a := layers (word (power s n)) s
    have h : height a.row x = 0 := power_shallow s n le_rfl (by rw [power_length];omega)
    have t := top_parent_none a.row (a.positive x)
    rw [h] at t
    simpa using a.rootsOne x t
  | of_succ i le ih =>
    have e := triangular le ih x 0 hx (by omega)
    rw [show s-i = s-(i+1)+1 by omega]
    simpa [rows] using e

theorem powers (s n : ℕ) : (power s n).values = (List.range (n+1)).map ((s+1)^·) := by
  apply List.ext_getElem
  · simp [power_length]
  intro i h _
  rw [List.getElem_map,List.getElem_range]
  have v := layer_value s n 0 (by omega) i (by rw [power_length] at h;omega)
  change (power s n).values[i]?.getD 1 = (s-0+1)^i at v
  simpa [List.getElem?_eq_getElem h] using v

theorem one_values (n : ℕ) : a n = (List.range (n+1)).map (3^·) := powers 2 n

/-- 低层的两次实际提取后，只剩全 1 行。 -/
theorem tower {n x : ℕ} (hx : x ≤ n) :
    let u := word (power 2 n)
    u.row.value x = 3^x ∧ u.extract.row.value x = 2^x ∧
      u.extract.extract.row.value x = 1 ∧
      ∀ i < 2, (level u i).height x = x ∧
        ∀ r < x, ((level u i).row r).parent x = some (x-1) := by
  refine ⟨layer_value 2 n 0 (by decide) x hx,layer_value 2 n 1 (by decide) x hx,
    by simpa [layers] using layer_value 2 n 2 le_rfl x hx,?_⟩
  intro i hi
  refine ⟨power_height hi hx,?_⟩
  intro r hr
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  exact power_parent hi hx (by omega)
end R5ZYLiftPosition
