import OmegaY.Expansion.Build

/-! 有限复算，只核对原生弱展开。 -/
set_option autoImplicit false
namespace R5TriAnchorSamples
open OmegaY

def step (xs : List Nat) (n : Nat) : List Nat :=
  match Expansion.expand xs n with
  | .ok ys => ys
  | .error _ => []

def path (v : List Nat) (limit : Nat) (start : List Nat) : Option (List Nat) := do
  let mut x := start
  let mut ns := []
  for _ in List.range limit do
    if x == v then return ns.reverse
    let i ← (List.range 3).find? fun i => decide (v ≤ step x i)
    x := step x i
    ns := i :: ns
  none

def certificate (k : Nat) (y : List Nat) : Option String := do
  let xs := [1,k+1]
  let ns ← path y 5000 xs
  if ns.foldl step xs == y then return String.join (ns.map toString)
  none

/-- 第二接缝前缀，删去的是最后的高点。 -/
def mark (k : Nat) : List Nat := [1,k,2,k+2,4]

def samples (k : Nat) : List (List Nat) :=
  [mark k, mark k ++ [8], mark k ++ [9]]

def seam (k : Nat) : Bool :=
  let a := step [1,k,3] 2
  a == mark k ++ [k+6] && step a 0 == mark k && a != step (mark k) 1 &&
    step [1,k,3] 1 == step (mark k) 0 &&
    (match Canonical.build a with
    | .ok m => m[4]!.toList.map (fun c => c.left.map (fun p => (p.column,p.index))) ==
        [none, some (3,0), some (2,1), some (2,2)]
    | .error _ => false)

def fixedRoot (k n : Nat) : Bool :=
  let blocks := (List.range (n+1)).flatMap fun i => [2+i,k+2+i]
  step (mark k) n == [1,k] ++ blocks &&
    step [1,2,k+2,4] n == [1] ++ blocks &&
    step (mark k ++ [9]) n == mark k ++ ((List.range n).map fun i => 8 * 2^i)

def earlier (n : Nat) : Bool :=
  let a := [1,3,4,2,5,8,10]
  let tail := (List.range n).flatMap fun i => [3+i,6+i,9+i,11+i]
  step (a ++ [4]) n == a ++ tail &&
    step (a ++ [4,5,7]) n == a ++ [4,5] ++ ((List.range n).map fun i => 6+i) &&
    step (a ++ [2]) n == (List.replicate (n+1) a).flatten

#eval (samples 4).map (certificate 4)
#eval step [1,4,3] 2
#eval (List.range 4).map (step (mark 4))
#eval (List.range 4).map (step (mark 4 ++ [9]))
#guard (List.range 4).all fun n =>
  let k := n+4
  (certificate k (mark k)).isSome &&
    (List.range (k+2)).all fun j => (certificate k (mark k ++ [j+5])).isSome
#guard (List.range 10).all fun n => seam (n+4)
#guard (List.range 6).all fun n => (List.range 5).all fun i => fixedRoot (i+4) n
#guard (List.range 6).all earlier

end R5TriAnchorSamples
