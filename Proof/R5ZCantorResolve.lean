import R5ZCantorFamily
/-! The index bound used by `resolve` is computed from the actual support.
    Gaps are allowed. Right after common renumbering the bound is the exact table size. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor.Codec
open Ordinal hiding zero
open scoped Ordinal
open R5Z.Cantor.Small (Label score limit)
variable {α : Type} {C : Codec α} {N : Names α} {xs ys : List α}

def width (C : Codec α) (es : List α) : Option ℕ :=
  (es.mapM C.index).map (fun ids => ids.foldl (fun n i => max n (i+1)) 0)

theorem maximum_le (l : List ℕ) (n k : ℕ) :
    l.foldl (fun n i => max n (i+1)) n ≤ k ↔ n ≤ k ∧ ∀ i ∈ l, i < k := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,List.forall_mem_cons,max_le_iff,and_assoc,Nat.add_one_le_iff]

theorem width_iff {k : ℕ} {es : List α} (h : C.width es = some k) (j : ℕ) :
    k ≤ j ↔ ∀ e ∈ es, ∀ i, C.index e = some i → i < j := by
  obtain ⟨l,q,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [maximum_le,and_iff_right (Nat.zero_le j)]
  constructor
  · intro p e m i g
    obtain ⟨b,v,w⟩ := Table.memberLeft (Table.map_iff.mp q) m
    rw [Option.some.inj (g.symm.trans w)]
    exact p _ v
  intro p i g
  obtain ⟨a,u,w⟩ := Table.memberRight (Table.map_iff.mp q) g
  exact p _ u i w

variable [LinearOrder α]

def resolveWidth (C : Codec α) (xs : List α) := C.width (C.directory xs)

namespace Ready
variable (p : C.Ready N) (n : Native N xs)
include p n

theorem safe_directory : (∀ x ∈ xs, N.score x < limit) ↔
    ∀ y ∈ C.directory xs, ∃ i, y = C.tag i ∧ C.index y = some i := by
  constructor
  · intro small y m
    obtain ⟨a,h,k⟩ := Table.inside.mp m
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,rfl⟩ := n x b
    exact (p.toCorrect.safe z).mp (by rw [← N.read];exact small _ b) y k
  intro s x b
  obtain ⟨z,rfl⟩ := n x b
  rw [N.read,p.toCorrect.safe z]
  exact fun y k => s _ (Table.inside.mpr ⟨_,List.mem_map_of_mem b,k⟩)

theorem safe_width (h : ∀ x ∈ xs, N.score x < limit) : ∃ k, C.resolveWidth xs = some k ∧
    ∀ j, k ≤ j ↔ ∀ e ∈ C.directory xs, ∀ i, e = C.tag i → i < j := by
  have s := (p.safe_directory n).mp h
  have a : ∃ is, (C.directory xs).mapM C.index = some is := by
    apply Table.map_all.mpr
    intro y m;obtain ⟨i,_,g⟩ := s y m
    exact ⟨_,g⟩
  obtain ⟨is,g⟩ := a
  let k := is.foldl (fun n i => max n (i+1)) 0
  have q : C.resolveWidth xs = some k := Option.map_eq_some_iff.mpr ⟨_,g,rfl⟩
  refine ⟨k,q,fun j => (width_iff q j).trans ?_⟩
  constructor
  · rintro u _ m i rfl;exact u _ m i (p.index _)
  intro u y m i b
  obtain ⟨t,e,r⟩ := s y m
  exact u _ m i (by rw [Option.some.inj (b.symm.trans r),e])

theorem exact_width (g : C.replace xs = some ys) : C.resolveWidth ys = some (C.directory xs).length := by
  obtain ⟨v,h⟩ := p.every n g
  obtain ⟨k,u,b⟩ := p.safe_width v h
  have eq : k = (C.directory xs).length := by
    apply le_antisymm
    · apply (b _).mpr
      rintro _ m i rfl
      obtain ⟨j,l,e⟩ := (p.member n g _).mp m
      rwa [p.toCorrect.tag_inj e]
    by_contra! r
    exact lt_irrefl _ ((b k).mp le_rfl _ ((p.member n g _).mpr ⟨k,r,rfl⟩) k rfl)
  rw [u,eq]

end Ready
end R5Z.Cantor.Codec
