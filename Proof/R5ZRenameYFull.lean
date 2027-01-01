import R5ZRenameYFullInternal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRenameYFull
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun R5ZRenameY
open OmegaY.Expansion.Dynamics (Expr)
open R5ZYZone (Internal Permitted Strict)
variable {w u v t : Word} {xs ys zs : Blocks} {f : Word → Option Word}

theorem checked_real (i : RealHead w)
    (e : (supportLeaves w).mapM f = some ys) (s : ys.Pairwise (· < ·))
    (c : ys.all YRestore.epsilon = true) :
    ∃ t, rename f w = some t ∧ RealHead t ∧ Permitted t ∧ R5ZYFirst.Native t ∧
      supportLeaves t = ys ∧ rename (lookup ys (supportLeaves w)) t = some w := by
  obtain ⟨t,r,_,_,_,_,y,z⟩ := checked_table i e s c
  obtain ⟨a,b,d⟩ := real i (checked_increasing i.1 e s c) r
  exact ⟨_,r,a,b,d,y,z⟩

theorem compressed_real (i : RealHead w) :
    ∃ t, compress w = some t ∧ RealHead t ∧ Permitted t ∧ Strict [t] ∧
      Admissible [t] ∧ rename (words.high (supportLeaves w)) t = some w := by
  obtain ⟨t,e,_,q,r⟩ := compressed_strict i.1
  obtain ⟨a,b,_⟩ := real i (lower_increasing i.1) e
  exact ⟨t,e,a,b,q,R5ZYFirst.admissible_iff.mpr
    ⟨fun _ m => (List.mem_singleton.mp m).symm ▸ a.1,List.pairwise_singleton _ _,q⟩,r⟩

/-- 任意共同 ε 表。整列是否合格恰由实际严格支撑决定。 -/
theorem checked_letters (p : ∀ w ∈ xs, Internal w) (s : Sorted xs) (b : xs ≠ [])
    (e : (R5ZRenameY.directory xs).mapM f = some zs) (o : zs.Pairwise (· < ·))
    (c : zs.all YRestore.epsilon = true) :
    ∃ ys, xs.mapM (rename f) = some ys ∧ (∀ w ∈ ys, Permitted w) ∧ Sorted ys ∧
      (Admissible ys ↔ Strict ys) ∧ ys.mapM (rename (lookup zs (R5ZRenameY.directory xs))) = some xs := by
  have inc := graph (directory_valid p) e o c
  have sub (w) (m : w ∈ xs) (x y) (g : Used w f x y) : Graph (R5ZRenameY.directory xs) f x y :=
    ⟨directory_mem.mpr ⟨_,m,g.1⟩,g.2⟩
  obtain ⟨ys,k⟩ : ∃ ys, xs.mapM (rename f) = some ys := by
    apply Table.map_all.mpr
    intro w m;apply rename_defined.mpr
    exact fun x h => Table.map_all.mp ⟨_,e⟩ x (directory_mem.mpr ⟨_,m,h⟩)
  have a := Table.map_iff.mp k
  have per (v) (m : v ∈ ys) : Permitted v := by
    obtain ⟨w,y,h⟩ := Table.memberRight a m
    exact R5ZYZone.domain.mpr (internal (p _ y) (restrict inc (sub _ y)) h)
  have d : Sorted ys := by
    apply sorted _ inc s
    apply List.forall₂_iff_get.mpr
    refine ⟨a.length_eq,?_⟩
    intro j q r
    exact walk (p _ (List.getElem_mem q)) inc (sub _ (List.getElem_mem q)) ((List.forall₂_iff_get.mp a).2 j q r)
  refine ⟨ys,k,per,d,?_,?_⟩
  · cases ys with
    | nil => exact (b (List.length_eq_zero_iff.mp a.length_eq)).elim
    | cons => rw [R5ZYFirst.permitted_iff,and_iff_right per,and_iff_right d]
  apply Table.reverse_map k
  intro w m v h
  apply inverse (p _ m) (restrict inc (sub _ m)) h
  intro x y g
  have u := List.getElem?_idxOf (sub _ m _ _ g).1
  obtain ⟨_,v,r⟩ := Table.column (Table.map_iff.mp e) u
  rw [lookup,(Table.lookup o).mpr (v.trans (r.symm.trans g.2)),Option.bind_some,u]

/-- 共同压名后自动满足严格支撑，允许同一名字在不同片反复出现。 -/
theorem compressed_letters (p : ∀ w ∈ xs, Internal w) (s : Sorted xs) (b : xs ≠ []) :
    ∃ ys, compressAll xs = some ys ∧ (∀ w ∈ ys, Permitted w) ∧ Sorted ys ∧ Strict ys ∧
      Admissible ys ∧ (∃! t : Expr, Epsilon t ∧ LetterRun.entry t.val = ys) ∧
      YRestore.read? ys = some (YRestore.restoreY ys) ∧
      ys.mapM (rename (words.high (R5ZRenameY.directory xs))) = some xs := by
  obtain ⟨ys,e,a,d,q,r⟩ := compressed_all p s
  have per (v) (m : v ∈ ys) : Permitted v := by
    obtain ⟨w,y,k⟩ := Table.memberRight (Table.map_iff.mp e) m
    exact R5ZYZone.domain.mpr (internal (p _ y) (lower_restrict p y) k)
  have j := (compressed_iff p s b e).mpr (fun v m => (permitted_iff (a v m)).mp (per _ m))
  refine ⟨ys,e,per,d,q,j,LetterRun.image.mp j,?_,r⟩
  obtain ⟨t,⟨u,k⟩,_⟩ := entry_image.mp j
  rw [YRestore.restore_entry u k,←(LetterRun.graph u).mpr k];exact YRestore.readback_checked u
end R5ZRenameYFull
