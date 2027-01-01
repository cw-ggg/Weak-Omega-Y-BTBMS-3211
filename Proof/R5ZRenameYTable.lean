import R5ZRenameYOrder
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
variable {a b c d u v w z t : Word} {xs ys : Blocks} {f : Word → Option Word}

def Graph (xs : Blocks) (f : Word → Option Word) (x y : Word) := x ∈ xs ∧ f x = some y

theorem graph (h : Table.Valid Y.score xs) (e : xs.mapM f = some ys)
    (s : ys.Pairwise (· < ·)) (c : ys.all YRestore.epsilon = true) :
    Increasing Y.score Y.score (Graph xs f) := by
  have col (x y) (p : Graph xs f x y) : ∃ j : ℕ, xs[j]? = some x ∧ ys[j]? = some y := by
    have u := List.getElem?_idxOf p.1
    obtain ⟨_,b,k⟩ := Table.column (Table.map_iff.mp e) u
    exact ⟨_,u,b.trans (k.symm.trans p.2)⟩
  have fixed (x y) (p : Graph xs f x y) : Ordinal.omega0 ^ Y.score y = Y.score y := by
    obtain ⟨_,_,b⟩ := col x y p
    obtain ⟨u,rfl,k⟩ := YRestore.epsilon_iff.mp (List.all_eq_true.mp c _ (List.mem_of_getElem? b))
    have r : Y.score u.val = OmegaY.Normalization.rank u :=
      (Y.read ⟨u,k.1⟩).trans (OmegaY.Normalization.generated_rank ⟨u,k.1⟩).symm
    rw [r];exact k.2
  refine ⟨fun p _ => fixed _ _ p,?_⟩
  intro x y u v a b
  obtain ⟨_,i,j⟩ := col _ _ a
  obtain ⟨_,l,r⟩ := col _ _ b
  have q := ylt u v (fixed _ _ a) (fixed _ _ b)
  rw [Ylt,decide_eq_true_eq] at q
  exact (h.rank x a.1 y b.1).symm.trans (((Table.lookup_lt h.order i l).symm.trans
    (Table.lookup_lt s j r)).trans q)

def joint (w u : Word) := words.directory (names w ++ names u)

theorem joint_mem : z ∈ joint w u ↔ z ∈ supportLeaves w ∨ z ∈ supportLeaves u := by
  simp only [joint,supportLeaves,member_directory,List.mem_append,or_and_right,exists_or]

theorem joint_valid (i : R5ZYZone.Internal w) (j : R5ZYZone.Internal u) : Table.Valid Y.score (joint w u) :=
  word_ready.valid (List.forall_mem_append.mpr ⟨native_names i,native_names j⟩)

theorem joint_order (i : R5ZYZone.Internal w) (j : R5ZYZone.Internal u)
    (k : Increasing Y.score Y.score (Graph (joint w u) f)) (e : ∀ x ∈ joint w u, ∃ y, f x = some y) :
    ∃ t v, rename f w = some t ∧ rename f u = some v ∧ (w < u ↔ t < v) := by
  obtain ⟨t,h⟩ := rename_defined.mpr (fun x m => e x (joint_mem.mpr (.inl m)))
  obtain ⟨v,g⟩ := rename_defined.mpr (fun x m => e x (joint_mem.mpr (.inr m)))
  exact ⟨t,v,h,g,Walk.order k (walk i k (fun _ _ a => ⟨joint_mem.mpr (.inl a.1),a.2⟩) h)
    (walk j k (fun _ _ a => ⟨joint_mem.mpr (.inr a.1),a.2⟩) g)⟩

theorem checked_order (i : R5ZYZone.Internal w) (j : R5ZYZone.Internal u)
    (e : (joint w u).mapM f = some ys) (s : ys.Pairwise (· < ·)) (c : ys.all YRestore.epsilon = true) :
    ∃ t v, rename f w = some t ∧ rename f u = some v ∧ (w < u ↔ t < v) :=
  joint_order i j (graph (joint_valid i j) e s c) (Table.map_all.mp ⟨_,e⟩)

theorem lower (p : Table.Valid Y.score xs) : Increasing Y.score Y.score (Graph xs (words.low xs)) := by
  constructor
  · rintro x y ⟨_,k⟩ _
    obtain ⟨j,_,rfl⟩ := Option.map_eq_some_iff.mp k
    rw [words_ok.tag,Small.epsilon]
  rintro x y u v ⟨_,a⟩ ⟨_,b⟩
  obtain ⟨j,f,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨k,g,rfl⟩ := Option.map_eq_some_iff.mp b
  rw [words_ok.tag,words_ok.tag];exact p.increasing.lt f g

theorem low_total (xs : Blocks) (x) (m : x ∈ xs) : ∃ y, words.low xs x = some y := by
  simp [low,Table.number,m]

theorem compressed_order (i : R5ZYZone.Internal w) (j : R5ZYZone.Internal u) :
    ∃ t v, rename (words.low (joint w u)) w = some t ∧ rename (words.low (joint w u)) u = some v ∧
      (w < u ↔ t < v) := joint_order i j (lower (joint_valid i j)) (low_total _)

end R5ZRenameY
