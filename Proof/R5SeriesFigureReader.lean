import R5SeriesFigureNest

/-! 两个方向的统一识别器。逐层恢复外部母项，只递归处理严格缩短的内部输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.Nest
open BTBMS (Forest)

structure Reader (α : Type) where
  key : Data → α
  size : α → ℕ
  undo : α → ℕ → α
  rest : ℕ → α → α
  read : α → Option Data
  graph : ∀ s p, read s = some p ↔ (∃ K, Reach K p) ∧ key p = s
  get : ∀ {K j p q}, Last j p → Matched K q → undo (key (plug j p q)) j = key p
  tail : ∀ {K j p q}, Last j p → tierY p.1 = K → Matched K q → rest j (key (plug j p q)) = key q
  grow : ∀ {K j p q}, Last j p → Matched K q → size (key (plug j p q)) = j + size (key q)
  pos : ∀ {K p}, Matched K p → 0 < size (key p)
  inj : ∀ {K k p q}, Inside K p → Inside k q → key p = key q → p = q

def readerY : Reader (List ℕ) where
  key := Prod.fst
  size := List.length
  undo := undoY
  rest := pullY
  read s := (Direct.toOrdinary s).map (fun x => (s,x))
  graph := by
    rintro s ⟨t,x⟩
    simp only [Option.map_eq_some_iff,Direct.graph,Prod.mk.injEq]
    constructor
    · rintro ⟨b,h,rfl,rfl⟩;exact ⟨h,rfl⟩
    rintro ⟨h,rfl⟩;exact ⟨_,h,rfl,rfl⟩
  get := fun b t => undo_Y b t
  tail := fun b h t => pull_Y b h t
  grow := fun b t => length b t
  pos := fun t => lt_of_lt_of_le (by decide : 0 < 5) t.length
  inj := fun a b h => Prod.ext h ((a.rank.identify b.rank).mp h)

def readerB : Reader Forest where
  key := Prod.snd
  size x := x.cols.length
  undo := undoB
  rest := pullB
  read x := (Direct.toWeak x).map (fun s => (s,x))
  graph := by
    rintro x ⟨s,y⟩
    simp only [Option.map_eq_some_iff,← Direct.inverse,Direct.graph,Prod.mk.injEq]
    constructor
    · rintro ⟨b,h,rfl,rfl⟩;exact ⟨h,rfl⟩
    rintro ⟨h,rfl⟩;exact ⟨_,h,rfl,rfl⟩
  get := fun b _ => undo_B b _
  tail := fun b _ t => pull_B b t
  grow := fun b t => measure b t
  pos := fun t => Nat.zero_lt_one.trans (columns t).1
  inj := fun a b h => Prod.ext ((a.rank.identify b.rank).mpr h) h

namespace Reader
variable {α : Type} [DecidableEq α]

def slot (r : Reader α) (f : α → Option Data) (s : α) (j : ℕ) : Option Data := do
  let p ← r.read (r.undo s j)
  if 3 ≤ j ∧ width p = j+1 ∧ (cols p)[j]? = some (Edge.lastCol j) then
    let q ← f (r.rest j s)
    if tierY p.1 = tierY q.1 ∧ q.2 < p.2 then
      let t := plug j p q
      if r.key t = s then some t else none
    else none
  else none

def stage (r : Reader α) (f : α → Option Data) (s : α) : Option Data :=
  match r.read s with
  | some q => some q
  | none => (List.range (r.size s)).findSome? (r.slot f s)

def parse (r : Reader α) : ℕ → α → Option Data :=
  Nat.rec (motive:=fun _ => α → Option Data) r.read (fun _ f => r.stage f)

def run (r : Reader α) (s : α) : Option Data := r.parse (r.size s) s

theorem zero (r : Reader α) : r.parse 0 = r.read := rfl

theorem succ (r : Reader α) (n : ℕ) : r.parse (n+1) = r.stage (r.parse n) := rfl

end Reader
end R5Series.Figure.Nest
