import R5ZRaiseTagsYScan
import R5ZHeadWF
import R5ZCantorFiniteTree
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZRaiseTagsY
open R5Z R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open R5Z.Letter hiding Stop
open R5ZZoneYRun R5ZTreeY R5ZTreeSY R5ZYZone R5ZRaisedY
variable {w d h z : Word}

theorem dir_flat {α : Type} {xs : List α} {f : α → Blocks} :
    z ∈ Codec.words.directory (xs.flatMap f) ↔ ∃ x ∈ xs, z ∈ Codec.words.directory (f x) := by
  simp only [member_directory,List.mem_flatMap]
  constructor
  · rintro ⟨v,⟨x,m,k⟩,y⟩;exact ⟨x,m,v,k,y⟩
  rintro ⟨x,m,v,k,y⟩;exact ⟨v,⟨x,m,k⟩,y⟩

theorem by_tree (a : RealHead w) : z ∈ supportLeaves w ↔ ∃ t ∈ trees w,
    z ∈ Codec.words.directory (Named.values t) ∨ ∃ h ∈ Named.heads t, z ∈ supportLeaves h := by
  rw [supportLeaves,original_names a,dir_flat]
  have eq {ds v} (m : (ds,v) ∈ packets (atHead true w)) :=
    R5ZTreeSY.graph_support (x:=z) (real_packet a.1 m).1 (fun d k =>
      R5ZYFirst.native_iff.mp ((real_packet a.1 m).2.2.2.2.2 d k).1)
  constructor
  · rintro ⟨⟨ds,v⟩,m,k⟩
    exact ⟨forest ds v,List.mem_map.mpr ⟨_,m,rfl⟩,(eq m).mp k⟩
  rintro ⟨_,m,k⟩
  obtain ⟨⟨ds,v⟩,p,rfl⟩ := List.mem_map.mp m
  exact ⟨_,p,(eq p).mpr k⟩

theorem support_book (a : RealHead w) : z ∈ supportLeaves w ↔
    z ∈ (book w).old ∨ ∃ h ∈ (book w).high, z ∈ supportLeaves h := by
  have b : Named.Covers Y Codec.words (trees w) (book w) := (directory a.1).1
  rw [by_tree a,b.old,dir_flat]
  simp only [b.high,List.mem_flatMap]
  constructor
  · rintro ⟨t,m,k|⟨h,y,g⟩⟩
    · exact .inl ⟨t,m,k⟩
    exact .inr ⟨h,⟨t,m,y⟩,g⟩
  rintro (⟨t,m,k⟩|⟨h,⟨t,m,y⟩,g⟩)
  · exact ⟨t,m,.inl k⟩
  exact ⟨t,m,.inr ⟨h,y,g⟩⟩

theorem old (a : yFace.Fin w) (m : z ∈ (book w).old) :
    ∃ i, z = Codec.words.tag i ∧ Codec.words.index z = some i := by
  obtain ⟨i,rfl⟩ := a.2 z ((support_book a.1).mpr (.inl m))
  exact ⟨i,rfl,Codec.word_ready.index i⟩

theorem high (a : yFace.Fin w) (m : h ∈ (book w).high) :
    yFace.Fin h ∧ h < w ∧ h.length < w.length := by
  obtain ⟨b,j,k⟩ := high_size a.1.1 m
  exact ⟨⟨b,fun _ y => a.2 _ ((support_book a.1).mpr (.inr ⟨_,m,y⟩))⟩,j,k⟩

theorem fin_iff (a : RealHead w) : yFace.Fin w ↔
    Named.SmallTails Y (trees w) ∧ ∀ h ∈ (book w).high, yFace.Fin h := by
  rw [Named.indexed_leaves Codec.word_ready (input a.1).toInput]
  constructor
  · exact fun f => ⟨fun _ m => old f m,fun _ m => (high f m).1⟩
  rintro ⟨l,r⟩
  refine ⟨a,fun z k => ?_⟩
  rcases (support_book a).mp k with m|⟨h,m,y⟩
  · obtain ⟨i,b,_⟩ := l _ m;exact ⟨i,b⟩
  exact (r _ m).2 _ y

theorem finite_tree (a : R5ZYFirst.Native d) (k : Tagged Codec.words (supportLeaves d)) :
    (∀ h ∈ Named.heads (tree d), yFace.Fin h) ∧
    (∀ v ∈ Named.values (tree d), Y.score v < Small.limit) := by
  refine ⟨fun h m => ⟨heads a _ m,fun _ b => k _ (head_subset a m b)⟩,?_⟩
  apply (Codec.word_ready.safe_directory (single (R5ZYFirst.native_iff.mp a)).data.2.2.1).mpr
  intro z m
  obtain ⟨i,rfl⟩ := k _ (values_subset a m)
  exact ⟨i,rfl,Codec.word_ready.index i⟩
end R5ZRaiseTagsY
