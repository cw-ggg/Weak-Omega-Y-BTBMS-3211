import R5SeriesFigureDirect

/-! 边界搜索由 Direct 恢复母项。普通侧展开，弱侧交给 build 构造。 -/
set_option autoImplicit false
namespace R5Series.Figure.FastEdge

def readY (s : List ℕ) (j : ℕ) : Option Data :=
  let v := undoY s j
  (Direct.toOrdinary v).map fun x => (v,x)

def readB (x : BTBMS.Forest) (j : ℕ) : Option Data :=
  let v := undoB x j
  (Direct.toWeak v).map fun s => (s,v)

def check (build : ℕ → List ℕ → ℕ → List ℕ) (N j : ℕ) (r : Edge.Reader) (f : Edge.Test) : Option Data := do
  let p ← r j
  if width p = j+1 ∧ (cols p)[j]? = some (Edge.lastCol j) then
    let n := N/j-2+1
    let q : Data := (build j p.1 n, (BTBMS.expand p.2 n).getD .empty)
    if f q then some q else none
  else none

def find (build : ℕ → List ℕ → ℕ → List ℕ) (N : ℕ) (r : Edge.Reader) (f : Edge.Test) : Option Data :=
  (Edge.slots N).findSome? fun j => check build N j r f

def toOrdinary (build : ℕ → List ℕ → ℕ → List ℕ) (s : List ℕ) : Option BTBMS.Forest :=
  (find build (s.length-2) (readY s) fun p => decide (p.1 = s)).map Prod.snd

def toWeak (build : ℕ → List ℕ → ℕ → List ℕ) (x : BTBMS.Forest) : Option (List ℕ) :=
  (find build x.cols.length (readB x) fun p => decide (p.2 = x)).map Prod.fst

variable {build : ℕ → List ℕ → ℕ → List ℕ}
  (b : ∀ {j p}, Last j p → ∀ n, build j p.1 (n+1) = (next p (n+1)).1)
include b

theorem check_eq {N j : ℕ} {r : Edge.Reader} (v : Edge.Valid r) (l : 3 ≤ j) (f : Edge.Test) :
    check build N j r f = Edge.check N j r f := by
  cases e : r j with
  | none => simp [check, Edge.check, e]
  | some p =>
    simp only [check, Edge.check, e, bind, Option.bind_some]
    split
    · next h =>
      have a : Last j p := ⟨l,h.1,h.2,v e⟩
      rw [b a (N/j-2)]
      rfl
    rfl

theorem find_eq (N : ℕ) {r : Edge.Reader} (v : Edge.Valid r) (f : Edge.Test) :
    find build N r f = Edge.find N r f := by
  unfold find Edge.find
  have h : ∀ j ∈ Edge.slots N, 3 ≤ j := by
    intro j hj
    simp [Edge.slots] at hj
    exact hj.2.1
  generalize Edge.slots N = js at *
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.findSome?_cons, List.findSome?_cons, check_eq b v h.1, ih h.2]

theorem forward (s : List ℕ) : toOrdinary build s = Edge.toOrdinary s := by
  have e : readY s = Edge.readY s := by
    funext j
    simp only [readY, Edge.readY, Direct.forward]
  rw [toOrdinary, e, find_eq b _ (Edge.validY s), Edge.toOrdinary]

theorem back (x : BTBMS.Forest) : toWeak build x = Edge.toWeak x := by
  have e : readB x = Edge.readB x := by
    funext j
    simp only [readB, Edge.readB, Direct.back]
  rw [toWeak, e, find_eq b _ (Edge.validB x), Edge.toWeak]

end R5Series.Figure.FastEdge
