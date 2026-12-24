import R4ForestF5

/-! The ordinary double-bare endpoint, with physical labels starting at zero. -/
set_option autoImplicit false
namespace R4Forest
open BTBMS BTBMS.Scan BTBMS.Closure

def pairRow (i j : Nat) : Column := [(i, Tree.empty), (j, Tree.empty)]

def qb : Forest := .node [[], [(0, .node [pairRow 1 1, pairRow 2 2, pairRow 3 3])]]

def address : List Nat := [2,1,2,0,1,1,0,1,0,0,1,0,0,0,2,2]

/-- A structurally recursive scan for the closed kernel computation. -/
private def count : Nat → List Key → List Key → Nat
  | 0, _, _ => 0
  | _+1, [], _ => 0
  | _+1, _ :: _, [] => 0
  | k+1, x :: xs, y :: ys =>
    match keyCmp x y with
    | .lt => count k xs (y :: ys) + 1
    | .eq => count k xs ys + 1
    | .gt => count k (x :: xs) ys

private theorem count_spec (k : Nat) (xs ys : List Key) (h : xs.length + ys.length ≤ k) :
    scanCount xs ys = count k xs ys := by
  induction k generalizing xs ys with
  | zero =>
    simp only [Nat.le_zero, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at h
    rw [h.1, scanCount, count]
  | succ k ih =>
    cases xs with
    | nil => rw [scanCount, count]
    | cons x xs =>
      cases ys with
      | nil => rw [scanCount, count]
      | cons y ys =>
        rw [scanCount, count]
        rw [ih xs (y :: ys) (by simp at *; omega), ih xs ys (by simp at *; omega),
          ih (x :: xs) ys (by simp at *; omega)]
        cases keyCmp x y <;> rfl

private theorem scan_eq : scanCount = fun xs ys => count (xs.length + ys.length) xs ys :=
  funext fun xs => funext fun ys => count_spec _ xs ys le_rfl

mutual
private def depth : Forest → Int
  | .node cs => depthCols cs
private def depthCols : List Column → Int
  | [] => -1
  | c :: cs => if cs.isEmpty then depthCol c else depthCols cs
private def depthCol : Column → Int
  | [] => -1
  | (_, h) :: es => if es.isEmpty then 1 + depth h else depthCol es
end

private theorem depth_eq : tailLayer = depth := by
  funext e
  induction e using tailLayer.induct (motive2 := fun cs => tailLayerCols cs = depthCols cs)
      (motive3 := fun c => tailLayerCol c = depthCol c) with
  | case1 cs ih => rw [tailLayer, depth, ih]
  | case2 => rw [tailLayerCols]; rfl
  | case3 c ih => rw [tailLayerCols, ih]; rfl
  | case4 _ _ _ ih => rw [tailLayerCols, ih]; rfl
  | case5 => rw [tailLayerCol]; rfl
  | case6 _ _ ih => rw [tailLayerCol, ih]; rfl
  | case7 _ _ _ ih => rw [tailLayerCol, ih]; rfl

private def lastMap {α β : Type} (f g : α → β) : List α → List β
  | [] => []
  | x :: xs => if xs.isEmpty then [g x] else f x :: lastMap f g xs

private theorem map_eq {α β : Type} : @mapLast α β = lastMap := by
  funext f g xs
  induction xs with
  | nil => rw [mapLast]; rfl
  | cons x xs ih =>
    cases xs with
    | nil => rw [mapLast]; rfl
    | cons y ys => rw [mapLast, ih]; rfl

private def put (r d : Nat) (Z : Forest) : Nat → Forest → Forest
  | 0, E => replaceAt r d Z 0 E
  | k + 1, .node cols =>
    .node (lastMap (Tree.mapCol (shiftVal r d))
      (lastMap (fun (p, h) => (shiftVal r d p, Tree.map (shiftVal r d) h))
        (fun (p, h) => (shiftVal r d p, put r d Z k h))) cols)

private theorem put_eq : replaceAt = put := by
  funext r d Z k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext E
    cases E
    rw [replaceAt, put, map_eq, map_eq, ih]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem qb_path : address.foldlM expand (seed 3) = some qb := by
  conv =>
    lhs
    arg 1
    ext e n
    unfold expand rootAppendingStart ascendReplace
    rw [scan_eq, depth_eq, put_eq, map_eq]
  decide +kernel

theorem qb_std : IsStd qb := by
  suffices ∀ (l : List Nat) (A : Forest), IsStd A → l.foldlM expand A = some qb → IsStd qb from
    this address _ (IsStd.seed 3) qb_path
  intro l
  induction l with
  | nil => intro A h h'; cases h'; exact h
  | cons i l ih =>
    intro A h run
    rw [List.foldlM_cons] at run
    cases e : expand A i with
    | none => rw [e] at run; cases run
    | some B => rw [e] at run; exact ih B (IsStd.expand i h e) run

def child (n : Nat) : Forest := (expand qb n).getD Tree.empty

theorem child_spec (n : Nat) : expand qb n = some (child n) ∧ IsStd (child n) ∧ child n < qb := by
  have src := std_inL qb_std
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp (expand_isSome src.1 src.2.1 src.2.2.2.1 src.2.2.2.2 n)
  have eq : child n = Y := by simp only [child, hY, Option.getD_some]
  rw [eq]
  exact ⟨hY, IsStd.expand n qb_std hY, expand_lt (by decide) src.1 src.2.1 hY⟩

theorem qb_cover {B : Forest} (std : IsStd B) (lt : B < qb) : B < child (mu B + 1) :=
  (cover std (std_inL qb_std) lt).2.2.2.2 (by decide)

/-- The dummy row and the first true row precede the `n` variable rows. -/
def block (n : Nat) : Forest := .node [[], [(0, .node
  (pairRow 1 1 :: pairRow 2 2 :: (List.range n).map (fun i => pairRow (3+i) 2)))]]

private def rowStep (j : Nat) (Z : Forest) : Forest :=
  .node (pairRow (3 + (j - 1) * 1) 2 :: Z.cols)

private theorem rows (n : Nat) (Z : Forest) :
    (iterDown rowStep n Z).cols = (List.range n).map (fun i => pairRow (3+i) 2) ++ Z.cols := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [iterDown, ih, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, rowStep,
      Tree.cols, Nat.succ_sub_one, Nat.mul_one]

set_option maxRecDepth 12000 in
theorem child_eq (n : Nat) : child n = block n := by
  unfold child expand rootAppendingStart ascendReplace
  rw [scan_eq, depth_eq, put_eq, map_eq]
  change Tree.node [[], [(0, .node (pairRow 1 1 :: pairRow 2 2 ::
    (iterDown rowStep n Tree.empty).cols))]] = block n
  rw [rows, show (Tree.empty : Forest).cols = [] from rfl, List.append_nil]
  rfl

#print axioms qb_path
#print axioms child_spec
#print axioms qb_cover
#print axioms child_eq
end R4Forest
