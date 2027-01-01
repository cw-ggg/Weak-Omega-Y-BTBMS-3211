import R5ZRaiseTagsBTLayer
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {d e h x y : Forest} {w : Layer}

theorem dir_flat {α : Type} {xs : List α} {f : α → List Forest} :
    x ∈ forests.directory (xs.flatMap f) ↔ ∃ a ∈ xs, x ∈ forests.directory (f a) := by
  simp only [R5ZTreeSB.mem_directory,List.mem_flatMap];grind

theorem part (v : R5ZTreeBT.Ready w) :
    x ∈ forests.directory (original w) ↔ x ∈ forests.directory (Named.values (packet w)) ∨
      ∃ h ∈ Named.heads (packet w), x ∈ supportLeaves h := by
  have a := R5ZTreeSB.packet_iff (x:=x) v.shape
  rw [v.back] at a;exact a

theorem support (u : Supplied d) : x ∈ supportLeaves d ↔
    x ∈ (book d).old ∨ ∃ h ∈ (book d).high, x ∈ supportLeaves h := by
  obtain ⟨y,_,a⟩ := raise u
  have c : Named.Covers B forests (packets d) (book d) :=
    Named.covers forest_ready (R5ZTreeBT.input_packets u)
  rw [← R5ZTreeSB.dir_names,(scans a).1,dir_flat,c.old,dir_flat]
  simp only [c.high,packets,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨w,k,m⟩
    rcases (part (R5ZTreeBT.prepared u k)).mp m with j|⟨h,i,z⟩
    · exact .inl ⟨_,⟨_,k,rfl⟩,j⟩
    exact .inr ⟨h,⟨_,⟨_,k,rfl⟩,i⟩,z⟩
  rintro (⟨_,⟨w,k,rfl⟩,m⟩|⟨h,⟨_,⟨w,k,rfl⟩,i⟩,z⟩)
  · exact ⟨_,k,(part (R5ZTreeBT.prepared u k)).mpr (.inl m)⟩
  exact ⟨_,k,(part (R5ZTreeBT.prepared u k)).mpr (.inr ⟨_,i,z⟩)⟩

theorem old (u : bFace.Fin d) : Tagged forests (book d).old :=
  fun x m => u.2 x ((support u.1.1).mpr (.inl m))

theorem indexed {xs : List Forest} (v : Tagged forests xs) (m : x ∈ xs) :
    ∃ i, x = forests.tag i ∧ forests.index x = some i ∧
      forests.moveSmall Codec.words x = some (Codec.words.tag i) := by
  obtain ⟨i,rfl⟩ := v x m
  exact ⟨_,rfl,forest_ready.index _,Codec.forests_ok.move_tag _ _⟩

theorem high (u : bFace.Fin d) (k : h ∈ (book d).high) : bFace.Fin h :=
  ⟨R5ZTreeBT.book_real u.1.1 k,fun x m => u.2 x ((support u.1.1).mpr (.inr ⟨_,k,m⟩))⟩

theorem packetTails (u : bFace.Fin d) : Named.SmallTails B (packets d) := by
  apply (Named.indexed_leaves forest_ready (R5ZTreeBT.input_packets u.1.1)).mpr
  intro x m
  obtain ⟨i,e,r,_⟩ := indexed (old u) m
  exact ⟨i,e,r⟩

theorem fin_iff (u : RealHead d) : bFace.Fin d ↔
    Tagged forests (book d).old ∧ ∀ h ∈ (book d).high, bFace.Fin h := by
  refine ⟨fun a => ⟨old a,fun _ => high a⟩,fun ⟨l,r⟩ => ⟨u,?_⟩⟩
  intro x m
  rcases (support u.1).mp m with k|⟨h,k,i⟩
  · exact l x k
  exact (r h k).2 x i
end R5ZRaiseTagsBT
