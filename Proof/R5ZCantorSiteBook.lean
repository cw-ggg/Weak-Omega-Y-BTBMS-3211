import R5ZCantorSiteRead
/-! Exact union of all head supports and the low leaf table of a batch of letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.Site
open Named (heads values height Admissible books Books)
variable {α β : Type} [LinearOrder α] {A : Site α} {N : Names α}
variable {S H : α → Prop} {ds : List α} {w : Books α α} {n : ℕ}

def spread (A : Site α) (w : Books α α) := w.old ++ w.high.flatMap A.q.support

structure Data (A : Site α) (N : Names α) (H : α → Prop) (w : Books α α) (xs : List α) : Prop where
  supply : ∀ h ∈ w.high, H h
  names : ∀ x, x ∈ A.spread w ↔ x ∈ xs
  order : Table.Valid N.score w.old

theorem dir {ls : List (List α)} {C : Codec α} {x : α} :
    x ∈ C.directory ls.flatten ↔ ∃ l ∈ ls, x ∈ C.directory l := by
  simp only [Codec.directory,Table.inside,List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨s,⟨y,⟨l,m,i⟩,rfl⟩,k⟩
    exact ⟨_,m,_,⟨_,i,rfl⟩,k⟩
  rintro ⟨l,m,s,⟨y,i,rfl⟩,k⟩
  exact ⟨_,⟨_,⟨_,m,i⟩,rfl⟩,k⟩

theorem Source.group (a : A.Source N S H) (u : ∀ d ∈ ds, S d)
    (b : ∀ d ∈ ds, A.size d ≤ n) : Admissible N n (ds.map A.tree) := by
  constructor
  · constructor
    · intro t i
      obtain ⟨d,m,rfl⟩ := List.mem_map.mp i
      exact (a.height_le (u _ m)).trans (b _ m)
    intro x m
    obtain ⟨t,l,i⟩ := List.mem_flatMap.mp m
    obtain ⟨d,k,rfl⟩ := List.mem_map.mp l
    exact (a.good d (u _ k)).native _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,i⟩)
  intro t i
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp i
  exact (a.good _ (u _ m)).ordered _ List.mem_cons_self

theorem Source.data (a : A.Source N S H) (p : A.Support S) (u : ∀ d ∈ ds, S d)
    (b : ∀ d ∈ ds, A.size d ≤ n) :
    A.Data N H (books A.c n (ds.map A.tree)) (ds.flatMap A.q.support) := by
  have l := Named.covers a.ready (a.group u b).toInput
  refine ⟨?_,?_,l.valid⟩
  · intro h m
    obtain ⟨t,k,i⟩ := List.mem_flatMap.mp ((l.high h).mp m)
    obtain ⟨d,w,rfl⟩ := List.mem_map.mp k
    exact a.real d (u _ w) _ i
  intro x
  rw [spread,List.mem_append,l.old,List.flatMap_def,dir]
  simp only [List.mem_map,List.mem_flatMap,l.high]
  constructor
  · rintro (⟨_,⟨_,⟨d,k,rfl⟩,rfl⟩,i⟩|⟨h,⟨_,⟨d,k,rfl⟩,m⟩,i⟩)
    · exact ⟨d,k,p.low (u _ k) i⟩
    exact ⟨d,k,p.head (u _ k) m i⟩
  rintro ⟨d,k,i⟩
  rcases (p _ (u _ k) _).mp i with t|⟨h,m,j⟩
  · exact .inl ⟨_,⟨_,⟨_,k,rfl⟩,rfl⟩,t⟩
  exact .inr ⟨_,⟨_,⟨_,k,rfl⟩,m⟩,j⟩

variable {xs : List α} {h : α}
omit [LinearOrder α] in
theorem high_subset (A : Site α) (m : h ∈ w.high) : A.q.support h ⊆ A.spread w :=
  fun _ k => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,k⟩)

theorem Data.high (a : A.Data N H w xs) (m : h ∈ w.high) : A.q.support h ⊆ xs :=
  fun _ k => (a.names _).mp (high_subset A m k)

theorem Data.low (a : A.Data N H w xs) : w.old ⊆ xs :=
  fun _ k => (a.names _).mp (List.mem_append_left _ k)
end R5Z.Cantor.Queries.Site
