import R5SeriesFigureBoard

/-! 秩相等的两种模式。最外层只接受整秩配对，指数位置允许低于其弱侧整秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Series.Figure.Nest.Board
variable {α : Type} [DecidableEq α] {K j i m : ℕ} {δ τ : Bool} {p q : Data} {r : Board α} {s : α}

def leaf (r : Board α) (δ : Bool) (s : α) : Option Data :=
  let k := r.tier s
  let q := Power.row k (r.size s - r.size (r.key (Power.row k 0)))
  if δ = true ∧ r.key (Power.root k) = s then some (Power.root k)
  else if r.key q = s then some q
  else if r.key (Power.cap k) = s then some (Power.cap k)
  else r.read s

def head (r : Board α) (τ : Bool) (s : α) (j : ℕ) : Option Data :=
  if τ then
    let p := Power.row (r.tier s) (j-2)
    if 2 ≤ j ∧ r.key p = r.unroll s j then some p else none
  else do
    let p ← r.read (r.undo s j)
    if 3 ≤ j ∧ width p = j+1 ∧ (cols p)[j]? = some (Edge.lastCol j) then some p else none

def slot (r : Board α) (δ : Bool) (f : α → Option Data) (s : α) (d : ℕ × Bool) : Option Data := do
  let j := d.1
  let τ := d.2
  if τ = false ∨ δ = true then
    let p ← r.head τ s j
    let q ← f (r.rest j s)
    if tierY p.1 = tierY q.1 ∧ q.2 < p.2 then
      let t := place τ j p q
      if r.key t = s then some t else none
    else none
  else none

def spots (n : ℕ) := (List.range n).flatMap fun j => [(j,false),(j,true)]

def stage (r : Board α) (δ : Bool) (f : α → Option Data) (s : α) : Option Data :=
  match r.leaf δ s with
  | some p => some p
  | none => (spots (r.size s)).findSome? (r.slot δ f s)

def parse (r : Board α) : ℕ → Bool → α → Option Data :=
  Nat.rec (motive:=fun _ => Bool → α → Option Data) r.leaf (fun _ f δ => r.stage δ (f true))

def run (r : Board α) (s : α) := r.parse (r.size s) false s

theorem succ (r : Board α) (i : ℕ) (δ : Bool) :
    r.parse (i+1) δ = r.stage δ (r.parse i true) := rfl

theorem leaf_sound (a : r.leaf δ s = some p) : (∃ K, Block K δ p) ∧ r.key p = s := by
  unfold leaf at a
  dsimp only at a
  split at a
  · next h => rw [← Option.some.inj a,h.1];exact ⟨⟨_,.ground⟩,h.2⟩
  split at a
  · next h => rw [← Option.some.inj a];exact ⟨⟨_,.row _⟩,h⟩
  split at a
  · next h => rw [← Option.some.inj a];exact ⟨⟨_,.cap⟩,h⟩
  obtain ⟨⟨_,h⟩,e⟩ := (r.graph _ _).mp a
  exact ⟨⟨_,.figure h⟩,e⟩

theorem head_sound (a : r.head τ s j = some p) : Axis (tierY p.1) τ j p := by
  cases τ with
  | true =>
    simp only [head,if_true] at a
    split at a
    case isFalse => contradiction
    rename_i h
    rw [← Option.some.inj a,(Power.row_matched _ _).tier]
    have b := Axis.base (K:=r.tier s) (j-2)
    rw [Nat.add_sub_of_le h.1] at b;exact b
  | false =>
    cases e : r.read (r.undo s j) with
    | none => simp [head,e] at a
    | some v =>
      simp only [head,Bool.false_eq_true,if_false,e,bind,Option.bind_some] at a
      split at a
      · next h =>
        rw [← Option.some.inj a]
        exact .site ⟨h.1,h.2.1,h.2.2,((r.graph _ _).mp e).1⟩ rfl
      contradiction

theorem head_eq (r : Board α) (a : Axis K τ j p) (h : Block K true q) (l : q.2 < p.2) :
    r.head τ (r.key (place τ j p q)) j = some p := by
  have t := r.tag (a.attach (.inr rfl) h l)
  cases a with
  | base m =>
    have e := r.pre (Axis.base m) h.inner
    simp [head,t,e,show 2+m-2=m by omega]
  | site a b =>
    have y := (r.graph (r.key p) p).mpr ⟨a.path,rfl⟩
    simp [head,r.previous (.site a b) h.inner,y,a.wide,a.len,Edge.lastCol_eq,a.mark]

end R5Series.Figure.Nest.Board
