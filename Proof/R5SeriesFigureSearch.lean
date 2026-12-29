import R5SeriesFigureJoin

/-! 末双头第二父号归零。两个方向都先恢复产生接缝的母项，再展开核对输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure.Edge

abbrev Reader := ℕ → Option Data
abbrev Test := Data → Bool

def readY (s : List ℕ) (j : ℕ) : Option Data :=
  let v := undoY s j
  (Figure.toOrdinary v).map fun x => (v,x)

def readB (x : BTBMS.Forest) (j : ℕ) : Option Data :=
  let v := undoB x j
  (Figure.toWeak v).map fun s => (s,v)

def slots (N : ℕ) := (List.range N).filter fun j => 3 ≤ j ∧ N % j = 0

def lastCol (j : ℕ) : TBMS.Native.Column := .snoc (.snoc .nil (j-1+1) .nil) 1 .nil

theorem lastCol_eq (j : ℕ) : lastCol j = Grid.dbl (j-1) 0 := rfl

def check (N j : ℕ) (r : Reader) (f : Test) : Option Data := do
  let p ← r j
  if width p = j+1 ∧ (cols p)[j]? = some (lastCol j) then
    let q := next p (N/j-2+1)
    if f q then some q else none
  else none

def find (N : ℕ) (r : Reader) (f : Test) := (slots N).findSome? fun j => check N j r f

def toOrdinary (s : List ℕ) := (find (s.length-2) (readY s) fun p => decide (p.1=s)).map Prod.snd

def toWeak (x : BTBMS.Forest) := (find x.cols.length (readB x) fun p => decide (p.2=x)).map Prod.fst

def Output (q : Data) := ∃ j p n, Last j p ∧ q = next p (n+1)

def Valid (r : Reader) := ∀ {j p}, r j = some p → ∃ K, Reach K p

variable {K j N n : ℕ} {p q : Data} {r : Reader} {f : Test}

theorem validY (s : List ℕ) : Valid (readY s) := by
  intro j p h
  simp only [readY,Option.map_eq_some_iff] at h
  obtain ⟨x,e,rfl⟩ := h;exact (Figure.graph _ _).mp e

theorem validB (x : BTBMS.Forest) : Valid (readB x) := by
  intro j p h
  simp only [readB,Option.map_eq_some_iff] at h
  obtain ⟨s,e,rfl⟩ := h;exact (Figure.graph _ _).mp ((Figure.inverse _ _).mpr e)

theorem sound (h : Valid r) (e : find N r f = some q) : Output q ∧ f q = true := by
  obtain ⟨a,j,b,v,u,_⟩ := List.findSome?_eq_some_iff.mp e
  have y : j ∈ slots N := by rw [v];simp
  have l : 3 ≤ j := by simp [slots] at y;exact y.2.1
  obtain ⟨p,s⟩ : ∃ p, r j = some p := by
    apply Option.ne_none_iff_exists'.mp
    intro v; simp [check,v] at u
  simp only [check,s,Option.bind_some,bind] at u
  split at u
  · next w =>
      split at u
      · next t =>
        cases Option.some.inj u
        exact ⟨⟨j,p,_,⟨l,w.1,w.2,h s⟩,rfl⟩,t⟩
      contradiction
  contradiction

theorem select (h : Last j p) (e : r j = some p) (a : f (next p (n+1)) = true) :
    ∃ q, find ((n+1+1)*j) r f = some q := by
  have l := h.wide
  have b : j < (n+1+1)*j := by rw [Nat.succ_mul, Nat.succ_mul];omega
  have k : j ∈ slots ((n+1+1)*j) := by simp [slots,l,b,Nat.mul_mod_left]
  have z : check ((n+1+1)*j) j r f = some (next p (n+1)) := by
    simp [check,e,lastCol_eq,h.len,h.mark,Nat.mul_div_cancel _ (by omega : 0 < j),a]
  apply Option.ne_none_iff_exists'.mp
  intro g
  have t := (List.findSome?_eq_none_iff.mp g) j k
  rw [z] at t;contradiction

theorem matchY (h : Last j p) (n : ℕ) :
    ∃ q, find ((next p (n+1)).1.length-2) (readY (next p (n+1)).1)
      (fun q => decide (q.1=(next p (n+1)).1)) = some q := by
  rw [(h.weak n).1,Nat.add_sub_cancel]
  apply select h _ (by simp)
  obtain ⟨_,g⟩ := h.path
  simp [readY,(h.weak n).2,(Figure.pair g).1]

theorem matchB (h : Last j p) (n : ℕ) :
    ∃ q, find (next p (n+1)).2.cols.length (readB (next p (n+1)).2)
      (fun q => decide (q.2=(next p (n+1)).2)) = some q := by
  have w := (h.ordinary (n+1)).1
  rw [width,cols,R4Validity.columns,List.length_map] at w
  rw [w]
  apply select h _ (by simp)
  obtain ⟨_,g⟩ := h.path
  simp [readB,(h.ordinary (n+1)).2,(Figure.pair g).2.1]

end R5Series.Figure.Edge
