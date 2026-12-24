import BFFinal
import OrdinalBridge.KCheck.KCoordinates

/-! Finite ordinary BTBMS paths from Limit[3]. All steps use Raw.walk and Raw.fs. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace KCheck
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

/- Physical notation uses one-based parents. An empty column is printed as (0),
   an empty height is omitted, and the slots of one column have commas. -/
mutual
  def physical : Expr → List Char
    | .nil => []
    | .snoc x c => physical x ++ '(' :: fields c ++ [')']
  def fields : Column → List Char
    | .nil => ['0']
    | .snoc c n x =>
      (if c = .nil then [] else fields c ++ [',']) ++ (toString n).toList ++
        (if x = .nil then [] else '^' :: physical x)
end

def display (x : Expr) := String.ofList (physical x)

structure Checked (a : Archive.Entry) (x : Expr) : Prop where
  path : walk (limitChild 3) a.path = some x
  length : a.path.length = a.steps
  form : display x = a.text

theorem Checked.generated {a : Archive.Entry} {x : Expr} (h : Checked a x) : Generated x :=
  ⟨3, walk_path h.path⟩

/-- Join partial walks without reducing the first part again. -/
private theorem joinWalk {x y z : Expr} {p q : List Nat}
    (h : walk x p = some y) (k : walk y q = some z) : walk x (p ++ q) = some z := by
  induction p generalizing x with
  | nil =>
    rw [walk] at h
    obtain rfl := Option.some.inj h
    exact k
  | cons n p ih =>
    rw [walk] at h
    split at h
    · contradiction
    next ne =>
      obtain ⟨t,ht,rest⟩ := Option.bind_eq_some_iff.mp h
      rw [List.cons_append, walk, if_neg ne, ht, Option.bind_some]
      exact ih rest

private theorem via {x z : Expr} {p : List Nat} (i : Nat) (y : Expr)
    (h : walk x (p.take i) = some y) (k : walk y (p.drop i) = some z) :
    walk x p = some z := by
  simpa only [List.take_append_drop] using joinWalk h k

/- The target expressions are constructed independently of the archived paths. -/
private def bare (p : Nat) : Column := .snoc .nil p .nil
private def two (p q : Nat) : Column := (bare p).snoc q .nil
private def copies (p n : Nat) := Column.ofEntries (List.replicate n (p, Expr.nil))
private def row (p : Nat) (cs : List Column) : Column := .snoc .nil p (Expr.ofColumns cs)
private def root (cs : List Column) := Expr.ofColumns (.nil :: cs)
private def common := row 1 [two 2 1]

def X := root [common, two 1 1, row 3 [two 4 1, bare 5]]
def localPoint := root [common, two 1 1, row 3 [two 4 1, bare 5, bare 6]]
def L := root [common, bare 2]
def qb := root [row 1 [two 2 2, two 3 3, two 4 4]]
def oldCap := root [row 1 [two 2 2, row 3 [two 4 2, bare 4]]]

private def doubled (p : Nat) := List.replicate 2 (bare p)
private def body (p n : Nat) : List Column :=
  [two (p+1) (p+1), row (p+2) [two (p+3) (p+1)],
   (row (p+3) (doubled (p+4))).snoc (p+2) (Expr.ofColumns (doubled (p+4))),
   row (p+4) (List.replicate n (bare (p+5)))]
private def headPair (p : Nat) := row p [two (p+1) (p+1), row (p+2) (doubled (p+3))]
private def resumed (p : Nat) := (headPair p).snoc 1 (Expr.ofColumns (body p 4))

def pair := root [row 1 (body 1 4), (headPair 2).snoc 2 .nil]
def restartPair := root [row 1 (body 1 4), resumed 2, resumed 3]
def low := root [row 1 (body 1 6), row 2 (body 2 6), row 3 (body 3 6)]

theorem checkX : Checked Archive.X X := ⟨by decide +kernel, rfl, rfl⟩
theorem checkLocal : Checked Archive.localPoint localPoint := ⟨by decide +kernel, rfl, rfl⟩
theorem checkL : Checked Archive.L L := ⟨by decide +kernel, rfl, rfl⟩
theorem checkQb : Checked Archive.qb qb := ⟨by decide +kernel, rfl, rfl⟩
theorem checkOldCap : Checked Archive.oldCap oldCap := ⟨by decide +kernel, rfl, rfl⟩

-- The paths to pair and low have a common first 115 steps.
private def fork := root [row 1 ((body 1 0).take 3 ++ [row 5 [bare 6, bare 7]])]
private theorem toFork : walk (limitChild 3) (Archive.pair.path.take 115) = some fork := by
  decide +kernel

theorem checkPair : Checked Archive.pair pair :=
  ⟨via 115 fork toFork (by decide +kernel), rfl, rfl⟩

theorem checkLow : Checked Archive.low low := by
  have h : Archive.low.path.take 115 = Archive.pair.path.take 115 := by decide +kernel
  refine ⟨via 115 fork ?_ (by decide +kernel), rfl, rfl⟩
  rw [h]
  exact toFork

theorem pair_child : Raw.fs pair 2 = some restartPair := by decide +kernel

theorem restart_address : Archive.restartPair.path = Archive.pair.path ++ [2] := rfl

theorem checkRestartPair : Checked Archive.restartPair restartPair := by
  refine ⟨?_, rfl, rfl⟩
  rw [restart_address]
  apply joinWalk checkPair.path
  rw [walk, if_neg (by decide), pair_child, Option.bind_some, walk]

theorem core_order : ExprLt qb restartPair ∧ ExprLt restartPair pair ∧
    ExprLt pair low ∧ ExprLt low oldCap := by
  unfold ExprLt
  decide +kernel

/- The four longer paths above oldCap. The cut positions identify actual
   intermediate expressions, never a new seed for a Generated proof. -/
private def strip (p : Nat) (tail : List Column) :=
  row p [two (p+1) (p+1), row (p+2) (two (p+3) (p+1) :: tail)]

def thin := root [strip 1 (List.replicate 4 (bare 4)), strip 2 (List.replicate 4 (bare 5)),
  strip 3 [bare 6]]
private def doubleTo (tail : List Column) :=
  root [strip 1 [copies 5 6], strip 2 [copies 6 6], strip 3 (copies 7 3 :: tail)]
def double := doubleTo []

theorem checkThin : Checked Archive.thin thin := ⟨by decide +kernel, rfl, rfl⟩
theorem checkDouble : Checked Archive.double double := by
  refine ⟨via 188 (doubleTo [bare 8]) ?_ ?_, rfl, rfl⟩ <;> decide +kernel

private def bandStart (p : Nat) (tail : List Column) :=
  let first (q : Nat) := row q (two (q+1) (p+1) :: List.replicate 3 (bare (q+1)))
  let slot := bare (p+5)
  [two (p+1) (p+1), first (p+2), first (p+3),
   ((row (p+4) [slot]).snoc (p+3) (Expr.ofColumns [slot])).snoc (p+2)
     (Expr.ofColumns (slot :: tail))]

private def bandBody (p : Nat) :=
  let next (q : Nat) := row q [two (q+1) (p+1)]
  let last (q : Nat) := (row q [bare (q+1)]).snoc (p+7) (Expr.ofColumns [two (q+1) (p+1)])
  bandStart p [] ++ [next (p+5), next (p+6), next (p+7), last (p+8), last (p+9)]

def bands := root [row 1 (bandBody 1), row 2 (bandBody 2), row 3 (bandBody 3)]

-- Steps 211, 449 and 611.
theorem checkBands : Checked Archive.bands bands := by
  refine ⟨via 211 (root [row 1 (bandStart 1 [bare 7])]) (by decide +kernel) ?_, rfl, rfl⟩
  apply via 238 (root [row 1 (bandBody 1 ++ [bare 6])]) <;> decide +kernel

private def tall (p : Nat) (tail : List Column) := row p [copies (p+1) 7, row (p+2) tail]
private def restartTo (tail : List Column) :=
  root [tall 1 [copies 4 6], tall 2 [copies 5 6], tall 3 tail]

def restart := restartTo [copies 6 3]

-- Steps 230, 469, 756, 983, 1057 and 1313.
theorem checkRestart : Checked Archive.restart restart := by
  refine ⟨?_, rfl, rfl⟩
  refine via 230 (root [tall 1 [copies 4 6, bare 4]]) (by decide +kernel) ?_
  refine via 239 (restartTo [copies 6 4]) (by decide +kernel) ?_
  refine via 287 (restartTo [copies 6 3, ((two 6 6).snoc 4 .nil).snoc 4 .nil])
    (by decide +kernel) ?_
  refine via 227 (restartTo [copies 6 3, (two 6 4).snoc 4 .nil]) (by decide +kernel) ?_
  apply via 74 (restartTo [copies 6 3, bare 6]) <;> decide +kernel

theorem generated : Generated X ∧ Generated localPoint ∧ Generated L ∧ Generated qb ∧
    Generated restartPair ∧ Generated pair ∧ Generated low ∧ Generated oldCap ∧
    Generated bands ∧ Generated thin ∧ Generated double ∧ Generated restart :=
  ⟨checkX.generated, checkLocal.generated, checkL.generated, checkQb.generated,
   checkRestartPair.generated, checkPair.generated, checkLow.generated, checkOldCap.generated,
   checkBands.generated, checkThin.generated, checkDouble.generated, checkRestart.generated⟩

theorem ascending : ExprLt X localPoint ∧ ExprLt localPoint L ∧ ExprLt L qb ∧
    ExprLt qb restartPair ∧ ExprLt restartPair pair ∧ ExprLt pair low ∧ ExprLt low oldCap ∧
    ExprLt oldCap bands ∧ ExprLt bands thin ∧ ExprLt thin double ∧ ExprLt double restart := by
  unfold ExprLt
  decide +kernel

#print axioms checkX
#print axioms checkLocal
#print axioms checkL
#print axioms checkQb
#print axioms checkRestartPair
#print axioms checkPair
#print axioms checkLow
#print axioms checkOldCap
#print axioms checkBands
#print axioms checkThin
#print axioms checkDouble
#print axioms checkRestart
#print axioms pair_child
#print axioms restart_address
#print axioms core_order
#print axioms generated
#print axioms ascending
end KCheck
