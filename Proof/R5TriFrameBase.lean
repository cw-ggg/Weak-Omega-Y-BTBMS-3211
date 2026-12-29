import R5TriAbsorbParent
import YNext.TreeClose
import YNext.Seek
import YNext.Quiet
import IBLPShift.Ranks

/-! B-positions in the cells are indexed by the immediately following leaf. -/
namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section

structure Marks where
  A : ℕ → Row → ℕ
  B : ℕ → Row → ℕ
  starA : ℕ → ℕ
  starB : ℕ → ℕ

def prev (F : Frame) (x : ℕ) (t : Row) : Row :=
  let S := (F.leaves x).filter (· < t)
  if h : S.Nonempty then S.max' h else 0

abbrev Marks.prior (M : Marks) (F : Frame) (x : ℕ) (t : Row) := M.B x (prev F x t)

def Site (F : Frame) (x : ℕ) (s : Row) := In F x s ∨ s = F.limit

def Calm (F : Frame) (M : Marks) (y : ℕ) (r : Line) : Prop :=
  r.count ≤ 2 ∨ ∃ x, x < y ∧ (r.pivot = M.starA x ∨
    ∃ s, Site F x s ∧ r.pivot = M.A x s)

/-- The marks on the rows in a fan are deliberately unconstrained. -/
structure Fan (X : Diagram) (q p v d cap : ℕ) : Prop where
  pts : (line X v).pts = [q,p,v]
  period : (line X v).period = 1
  space : v + (d-1) < cap
  siblings : ∀ i, 0 < i → i < d →
    (line X (v+i)).pts = [q,p,v,v+i] ∧ (line X (v+i)).period = 2

structure Cells (F : Frame) (M : Marks) (x y : ℕ) (s : Row) (r : Line) : Prop where
  large : 1 < r.period
  head : r.minPt = M.B x 0
  left : ∀ t, In F x t → t ≤ s → Cell r (M.prior F x t) (M.A x t) (M.prior F y t)
  right : ∀ t, In F x t → t < s → Cell r (M.A x t) (M.B x t) (M.A y t)

structure StraightA (F : Frame) (M : Marks) (x y : ℕ) (s : Row) (r : Line) : Prop
    extends Cells F M x y s r where
  pivot : r.pivot = M.A x s
  center : r.center = M.B x s

structure StraightB (F : Frame) (M : Marks) (x y : ℕ) (s : Row) (r : Line) : Prop
    extends Cells F M x y s r where
  last : Cell r (M.A x s) (M.B x s) (M.A y s)
  pivot : r.pivot = M.B x s
  center : ∀ d, Adj F x s d → r.center = M.A x (Row.bump s d)

structure Relay (r : Line) (head q p v Q P : ℕ) : Prop where
  large : 1 < r.period
  low : head ≤ r.minPt
  pivot : r.pivot = v
  left : Cell r q p Q
  right : Cell r p v P

def Extra (X : Diagram) (M : Marks) (q p v : ℕ → ℕ) (y d cap : ℕ) : Prop :=
  Fan X (q y) (p y) (v y) d cap ∨ ∃ x, x < y ∧
    Relay (line X (v y)) (M.B x 0) (q x) (p x) (v x) (q y) (p y)

structure PairAt (F : Frame) (X : Diagram) (M : Marks) (y : ℕ) (t : Row) : Prop where
  first : Qedge X (M.prior F y t) (M.A y t)
  second : Qedge X (M.A y t) (M.B y t)
  calm : Calm F M y (line X (M.A y t))

structure Leaf (F : Frame) (X : Diagram) (M : Marks) (y : ℕ) (s : Row) : Prop where
  pair : PairAt F X M y s
  parent : ∀ x, MaxIn F s x y → StraightA F M x y s (line X (M.A y s)) ∧
    StraightB F M x y s (line X (M.B y s))
  root : NoIn F s y → Calm F M y (line X (M.B y s))
  fan : NoIn F s y → ∀ a d, Row.bump a d = s → 0 < d → ∀ j, Adj F y s j →
    Fan X (M.prior F y s) (M.A y s) (M.B y s) d (M.A y (Row.bump s j))

structure Boundary (K : ℕ) (F : Frame) (X : Diagram) (M : Marks) (y : ℕ) : Prop where
  pair : PairAt F X M y F.limit
  extra : Extra X M (fun x => M.prior F x F.limit) (fun x => M.A x F.limit)
    (fun x => M.B x F.limit) y K (M.starA y)

structure Star (F : Frame) (X : Diagram) (M : Marks) (y : ℕ) : Prop where
  first : Qedge X (M.B y F.limit) (M.starA y)
  second : Qedge X (M.starA y) (M.starB y)
  calm : Calm F M y (line X (M.starA y))
  extra : Extra X M (fun x => M.B x F.limit) M.starA M.starB y 1 (M.starB y + 1)

structure Layout (K : ℕ) (F : Frame) (X : Diagram) (M : Marks) : Prop where
  path : IBLP.Path IBLP.D X
  frame : TreeBook.Sound F K
  width : 0 < F.width
  leaf : ∀ ⦃y s⦄, y < F.width → In F y s → Leaf F X M y s
  boundary : ∀ ⦃y⦄, y < F.width → Boundary K F X M y
  star : ∀ ⦃y⦄, y+1 < F.width → Star F X M y
  gap : ∀ ⦃x y⦄, x < y → y < F.width → M.starB x < M.B y 0 ∧ Under X (M.starB x) (M.B y 0)

structure Tails (F : Frame) (X : Diagram) (M : Marks) (m : ℕ) (v : ℕ → ℕ) : Prop where
  pos : 0 < m
  base : v 0 = M.B (F.width-1) F.limit
  first : v 1 = M.starA (F.width-1)
  step : ∀ i, i < m → v i < v (i+1) ∧ Under X (v i) (v (i+1))
  last : v m = X.length

def Full (K : ℕ) (F : Frame) (X : Diagram) : Prop :=
  ∃ M, Layout K F X M ∧ Star F X M (F.width-1) ∧ M.starB (F.width-1) = X.length

def Work (K : ℕ) (F : Frame) (X : Diagram) (m : ℕ) : Prop :=
  ∃ M, Layout K F X M ∧ ∃ v, Tails F X M m v

end
end R5TriFrame
