import R5ZLiftStableTransferNative

/-! 成功的有限换名反映空尾。逐项转写也能双向恢复恰好一个元素的列表。 -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun.StableTransfer
open Named (mapAt values)
variable {α β : Type} {f k : α → Option β} {n : ℕ} {x a : α} {y b : β}
  {s u : Named α α} {t v : Named β β}

theorem node_map (e : mapAt f k n (.node x s u) = some (Named.node y t v)) :
    f x = some y ∧ mapAt f k (n-1) s = some t ∧ mapAt f k (n-1) u = some v := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (f x).bind (fun j => (mapAt f k n s).bind fun l =>
      (mapAt f k n u).bind fun r => some (Named.node j l r)) = some (Named.node y t v) at e
    obtain ⟨_,i,g⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,j,h⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨_,p,o⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := Named.node.inj (Option.some.inj o)
    exact ⟨i,j,p⟩

theorem empty_child (e : mapAt f k n s = some t)
    (tail : ∀ z ∈ values s, ∀ r, k z = some r → (z = a ↔ r = b)) :
    s = .tail a ↔ t = .tail b := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases s with
    | tail z =>
      change (k z).map Named.tail = some t at e
      obtain ⟨r,u,rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [Named.tail.injEq]
      exact tail z List.mem_cons_self r u
    | node h l r =>
      change (f h).bind (fun j => (mapAt f k n l).bind fun i =>
        (mapAt f k n r).bind fun q => some (Named.node j i q)) = some t at e
      obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,_,j⟩ := Option.bind_eq_some_iff.mp g
      obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp j
      obtain rfl := Option.some.inj q
      constructor <;> intro impossible <;> cases impossible

variable {xs : List α} {ys : List β}

theorem nil_iff (e : xs.mapM f = some ys) : xs = [] ↔ ys = [] := by
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,(Table.map_iff.mp e).length_eq]

theorem singleton_iff (e : xs.mapM f = some ys) (y : β) :
    ys = [y] ↔ ∃ x, xs = [x] ∧ f x = some y := by
  constructor
  · rintro rfl
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (Table.map_iff.mp e).length_eq
    obtain ⟨z,m,h⟩ := (mem_image e y).mp List.mem_cons_self
    exact ⟨x,rfl,List.mem_singleton.mp m ▸ h⟩
  rintro ⟨x,rfl,j⟩
  rw [List.mapM_cons,j,List.mapM_nil] at e
  exact (Option.some.inj e).symm

theorem singleton_test (e : xs.mapM f = some ys) {U : α → Prop} {V : β → Prop}
    (check : ∀ x ∈ xs, ∀ y, f x = some y → (U x ↔ V y)) :
    (∃ x, xs = [x] ∧ U x) ↔ ∃ y, ys = [y] ∧ V y := by
  constructor
  · rintro ⟨x,rfl,u⟩
    obtain ⟨y,_,j⟩ := Table.memberLeft (Table.map_iff.mp e) List.mem_cons_self
    exact ⟨y,(singleton_iff e y).mpr ⟨x,rfl,j⟩,(check x List.mem_cons_self y j).mp u⟩
  rintro ⟨y,h,v⟩
  obtain ⟨x,rfl,j⟩ := (singleton_iff e y).mp h
  exact ⟨x,rfl,(check x List.mem_cons_self y j).mpr v⟩

variable [LinearOrder α] [LinearOrder β] {N : Names α} {M : Names β}
  {A : Site α} {D : Site β}

/-- 外尾本身在源树中出现，故可用两次有限尾的逆读判空，无需给定反向头函数。 -/
theorem empty_tail (p : A.c.Ready N) (q : D.c.Ready M) (z : A.Empty D)
    (a : R5ZTipTails.Tail N A.empty) (u : R5ZTipTails.Tail N x)
    (e : A.c.changeSmall D.c x = some y) : x = A.empty ↔ y = D.empty := by
  have g : A.c.changeSmall D.c A.empty = some D.empty := z _
  constructor
  · rintro rfl
    exact Option.some.inj (e.symm.trans g)
  rintro rfl
  obtain ⟨_,j,k,_⟩ := R5ZTipTails.change p q u
  obtain ⟨_,l,m,_⟩ := R5ZTipTails.change p q a
  rw [Option.some.inj (j.symm.trans e)] at k
  rw [Option.some.inj (l.symm.trans g)] at m
  exact Option.some.inj (k.symm.trans m)
end R5Z.Cantor.Queries.LiftRun.StableTransfer
