import R5SeriesFigureUndo

/-! 两边共用的语法，先读外部母项，再递归读严格缩短的内层。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Nest
open BTBMS (Forest Tree)
variable {K j i : ℕ} {δ τ : Bool} {p q : Data}

def undoRoot (x : Forest) (j : ℕ) : Forest := .node (x.cols.take j ++ [Program.D])

theorem Axis.undo_root (b : Axis K true j p) (q : Data) :
    undoRoot (place true j p q).2 j = p.2 := by
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,b.size.2];omega
  rw [undoRoot,place,Tree.cols,List.take_append_of_le_length w.ge,List.take_of_length_le w.le]
  suffices p.2.cols.take j ++ [Program.D] = p.2.cols by rw [this];cases p.2;rfl
  cases b with
  | base m =>
    have d : (Power.row K m).2.cols.length = 2+m+1 := (Axis.size (Axis.base m)).2
    have e : (Program.header K ++ List.replicate m Program.D).length = 2+m := by
      change (Program.header K ++ List.replicate (m+1) Program.D).length = 2+m+1 at d
      rw [List.length_append,List.length_replicate] at d ⊢;omega
    change (Program.header K ++ List.replicate (m+1) Program.D).take _ ++ _ = Program.header K ++ List.replicate (m+1) Program.D
    rw [List.replicate_succ',← List.append_assoc,List.take_append_of_le_length e.ge,List.take_of_length_le e.le]

structure Board (α : Type) extends Reader α where
  tier : α → ℕ
  unroll : α → ℕ → α
  rows : ∀ K m, size (key (Power.row K m)) = size (key (Power.row K 0)) + m
  tag : ∀ {K δ p}, Block K δ p → tier (key p) = K
  unique : ∀ {K k δ p q}, Block K δ p → Block k δ q → key p = key q → p = q
  larger : ∀ {K τ j p q}, Axis K τ j p → Local K q → size (key (place τ j p q)) = j + size (key q)
  positive : ∀ {K p}, Local K p → 0 < size (key p)
  previous : ∀ {K j p q}, Axis K false j p → Local K q → undo (key (place false j p q)) j = key p
  pre : ∀ {K j p q}, Axis K true j p → Local K q → unroll (key (place true j p q)) j = key p
  recover : ∀ {K τ j p q}, Axis K τ j p → Local K q → rest j (key (place τ j p q)) = key q

def boardY : Board (List ℕ) where
  toReader := readerY
  tier := tierY
  unroll := undoY
  rows K m := by
    change (Power.row K m).1.length = (Power.row K 0).1.length + _
    rw [(Axis.base _).size.1,(Axis.base _).size.1];omega
  tag h := h.inner.tier
  unique := by
    intro K k δ p q a b h
    obtain rfl : K = k := a.inner.tier.symm.trans ((congrArg tierY h).trans b.inner.tier)
    exact Prod.ext h ((a.inner.identify b.inner).mp h)
  larger := fun b t => b.length t
  positive := fun t => lt_of_lt_of_le (by decide : 0 < 4) t.length
  previous := fun b t => b.undo_Y t
  pre := fun b t => b.undo_Y t
  recover := fun b t => b.pull_Y t

def boardB : Board Forest where
  toReader := readerB
  tier := tierB
  unroll := undoRoot
  rows K m := by
    change (Power.row K m).2.cols.length = (Power.row K 0).2.cols.length + _
    rw [(Axis.base _).size.2,(Axis.base _).size.2];omega
  tag h := h.tier
  unique := by
    intro K k δ p q a b h
    obtain rfl : K = k := a.tier.symm.trans ((congrArg tierB h).trans b.tier)
    exact Prod.ext ((a.inner.identify b.inner).mpr h) h
  larger := fun b t => b.measure t
  positive := fun t => Nat.zero_lt_one.trans t.columns.1
  previous := by
    intro K j p q b _
    cases b with
    | site a _ => exact undo_B a q
  pre := fun b _ => b.undo_root _
  recover := fun b t => b.pull_B t

end R5Series.Figure.Nest
