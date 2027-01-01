import R5ZCantorHeadNative

namespace R5ZOuterFuel
variable {α β : Type}

/-- 每次成功有自己的预算，增加预算保留同一输出。 -/
structure Approximates (g : ℕ → α → Option β) (f : α → Option β) : Prop where
  graph : ∀ x y, f x = some y ↔ ∃ n, g n x = some y
  grow : ∀ n m, n ≤ m → ∀ x y, g n x = some y → g m x = some y

/-- 固定输入后，组合中间值时继续使用同一个预算参数。 -/
structure AtBudget (g : ℕ → Option β) (f : Option β) : Prop where
  graph : ∀ y, f = some y ↔ ∃ n, g n = some y
  grow : ∀ {n m}, n ≤ m → ∀ {y}, g n = some y → g m = some y

variable {g : ℕ → α → Option β} {f : α → Option β}

theorem Approximates.atInput (a : Approximates g f) (x : α) : AtBudget (fun n => g n x) (f x) :=
  ⟨a.graph x,fun {n m} l {y} => a.grow n m l x y⟩

theorem pointwise (a : ∀ x, AtBudget (fun n => g n x) (f x)) : Approximates g f :=
  ⟨fun x => (a x).graph,fun _ _ l x _ => (a x).grow l⟩

theorem constant (x : Option α) : AtBudget (fun _ => x) x :=
  ⟨fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩,fun _ _ h => h⟩

namespace AtBudget
variable {u : ℕ → Option α} {v : Option α}

theorem bind {k : ℕ → α → Option β} {l : α → Option β} (a : AtBudget u v)
    (b : ∀ x, AtBudget (fun n => k n x) (l x)) :
    AtBudget (fun n => (u n).bind (k n)) (v.bind l) where
  graph y := by
    constructor
    · intro e
      obtain ⟨x,r,s⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨i,p⟩ := (a.graph _).mp r
      obtain ⟨j,q⟩ := ((b x).graph _).mp s
      exact ⟨max i j,Option.bind_eq_some_iff.mpr
        ⟨x,a.grow (le_max_left _ _) p,(b x).grow (le_max_right _ _) q⟩⟩
    · rintro ⟨n,e⟩
      obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp e
      exact Option.bind_eq_some_iff.mpr ⟨x,(a.graph _).mpr ⟨n,p⟩,((b x).graph _).mpr ⟨n,q⟩⟩
  grow h _ e := by
    obtain ⟨x,p,q⟩ := Option.bind_eq_some_iff.mp e
    exact Option.bind_eq_some_iff.mpr ⟨x,a.grow h p,(b x).grow h q⟩

theorem map (a : AtBudget u v) (l : α → β) :
    AtBudget (fun n => (u n).map l) (v.map l) := by
  have eq (o : Option α) : o.map l = o.bind (fun x => some (l x)) := by cases o <;> rfl
  simpa only [eq] using
    a.bind (k := fun _ x => some (l x)) (l := fun x => some (l x)) (fun x => constant _)

end AtBudget

theorem Approximates.mapM (a : Approximates g f) (xs : List α) :
    AtBudget (fun n => xs.mapM (g n)) (xs.mapM f) := by
  induction xs with
  | nil => exact constant (some [])
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind]
    apply (a.atInput x).bind
    intro y
    apply ih.bind
    intro ys
    exact constant (some (y :: ys))

end R5ZOuterFuel
