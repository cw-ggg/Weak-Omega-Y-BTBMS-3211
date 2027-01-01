import R5ZCantorTable
/-! The dictionary of a family of ordinary values is shared across their comparisons. -/
set_option autoImplicit false
namespace R5Z.Cantor.Table
open R5Z.Cantor.Small (Label score)
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} [LinearOrder α] {r : α → Ordinal.{0}} {w : List α}
variable {a b : Sized α} {t u : Label}

theorem compressed (v : Valid r w) (h : Normal r a.term) (p : compress w a = some t) :
    Normal score t.term ∧ (∀ i ∈ leaves t.term, i < w.length) ∧
    (∀ i, i ∈ leaves t.term ↔ ∃ x ∈ leaves a.term, w[i]? = some x) := by
  have c := Across.change p
  refine ⟨c.lawful v.increasing h,expand_iff.mp ?_,?_⟩
  · obtain ⟨y,g,_⟩ := (roundtrip v.order a t).mp ⟨t,p,rfl⟩
    exact ⟨y,g⟩
  intro i
  constructor
  · intro m
    obtain ⟨x,k,y⟩ := c.reverse.each m
    exact ⟨_,k,(lookup v.order).mp y⟩
  rintro ⟨x,m,k⟩
  obtain ⟨y,l,g⟩ := c.each m
  rwa [← Option.some.inj (g.symm.trans ((lookup v.order).mpr k))]

theorem joint (v : Valid r w) (h : Normal r a.term) (g : Normal r b.term)
    (p : compress w a = some t) (q : compress w b = some u) :
    (val r a.term < val r b.term ↔ val score t.term < val score u.term) ∧
    (val r a.term = val r b.term ↔ t.term = u.term) := by
  have x := Across.change p
  have y := Across.change q
  exact ⟨x.strict v.increasing y h g,(x.equal v.increasing y h g).trans
    (Small.unique (x.lawful v.increasing h) (y.lawful v.increasing g)).symm⟩

/-- Every allocated index occurs in the output for some zone. -/
theorem used {xs : List (Sized α)} (v : Valid r (names xs))
    (h : ∀ a ∈ xs, Normal r a.term) (i : ℕ) : i < (names xs).length ↔
    ∃ a ∈ xs, ∃ t, compress (names xs) a = some t ∧ i ∈ leaves t.term := by
  refine ⟨fun l => ?_,?_⟩
  · obtain ⟨a,m,p⟩ := inside.mp (List.getElem_mem (l:=names xs) l)
    obtain ⟨t,g⟩ := full m
    exact ⟨a,m,t,g,((compressed v (h a m) g).2.2 i).mpr ⟨_,p,List.getElem?_eq_getElem l⟩⟩
  rintro ⟨a,m,t,p,j⟩
  exact (compressed v (h a m) p).2.1 _ j

/-- A new high name starts at the first index not already used by a zone. -/
theorem least_fresh {xs : List (Sized α)} (v : Valid r (names xs))
    (h : ∀ a ∈ xs, Normal r a.term) (k : ℕ) : (names xs).length ≤ k ↔
    ∀ a ∈ xs, ∀ t, compress (names xs) a = some t → ∀ i ∈ leaves t.term, i < k := by
  constructor
  · intro b a m t p i e;exact ((compressed v (h a m) p).2.1 _ e).trans_le b
  intro e
  by_contra! u
  obtain ⟨a,m,t,p,q⟩ := (used v h k).mp u
  exact lt_irrefl k (e a m t p k q)

variable {s : β → Ordinal.{0}} {f : α → Option β} {bs : List β}

def Parallel (f : α → Option β) (w : List α) (bs : List β) :=
  List.Forall₂ (fun x y => f x = some y) w bs

omit [LinearOrder α] in
theorem column (p : Parallel f w bs) {i : ℕ} {x : α} (e : w[i]? = some x) :
    ∃ y, bs[i]? = some y ∧ f x = some y := by
  unfold Parallel at p
  induction p generalizing i with
  | nil => simp at e
  | cons a _ ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj e;exact ⟨_,rfl,a⟩
    | succ => exact ih e

/-- Expanding the temporary indices with the translated table is pointwise substitution. -/
theorem refill (o : w.Pairwise (· < ·)) (p : Parallel f w bs) (k : compress w a = some t) :
    ∃ u v, expand bs t = some u ∧ changeNames f a = some v ∧ u.term = v.term := by
  have z := Across.change k
  have r : ∃ u, expand bs t = some u := by
    apply accepts.mpr
    intro i m
    obtain ⟨x,_,b⟩ := z.reverse.each m
    obtain ⟨y,h,_⟩ := column p ((lookup o).mp b)
    exact ⟨y,h⟩
  obtain ⟨u,q⟩ := r
  have c := z.compose (Across.change q)
  have g : run f a.budget a.term = some u.term := by
    apply c.execute _ a.bound
    rintro x y ⟨i,b,j⟩
    obtain ⟨d,e,v⟩ := column p ((lookup o).mp b)
    rwa [← Option.some.inj (e.symm.trans j)]
  obtain ⟨v,b,y⟩ := change_iff.mpr g
  exact ⟨_,_,q,b,y.symm⟩

end R5Z.Cantor.Table
