import R5ZRaiseTagsBTWord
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
open R5Z.Cantor (Y)

theorem prices (a : Raised b d y) (k : x ∈ vals y) :
    (∃ w ∈ (lifted d).2, Charged b w x) ∧ (∃ z, B.raw z = x) ∧ B.score x < R5Z.Cantor.Small.limit := by
  obtain ⟨w,m,r,_⟩ := R5Z.Cantor.Table.memberRight (scans a).2 k
  obtain ⟨z,rfl,i,h⟩ := R5ZRaiseNativeBT.price_bound r
  obtain ⟨t,e,_,q⟩ := finite_rank i
  rw [e] at h
  refine ⟨⟨_,m,r⟩,⟨z,rfl⟩,?_⟩
  rw [R5Z.Cantor.b_score]
  exact (((R5TriProbe.compare _ _).mpr h).trans_eq q).trans (R5Global.Layers.Eps.strict _ _)

theorem directory (a : Raised b d y) : Tagged forests (forests.directory (vals y)) := by
  have r := (forest_ready.safe_directory (xs:=vals y) (fun _ k => (prices a k).2.1)).mp
    (fun _ k => (prices a k).2.2)
  intro x m;obtain ⟨i,e,_⟩ := r x m;exact ⟨i,e⟩

theorem dense (u : Supplied d) (g : raiseHead d = some y) : forests.directory (vals y) =
    (List.range ((book d).old.length + (book d).high.length)).map forests.tag := by
  obtain ⟨xs,t,_,_,_,_,e⟩ := R5ZTreeBT.promote_run u
  rw [Option.some.inj (((recut_iff u).mpr g).2.1.symm.trans t),e]

theorem supplied (a : Raised b d y) (u : RealHead d) (k : e ∈ scanLetters y) : Supplied e :=
  (valid_iff.mp (R5ZRaiseNativeBT.read a u).1.1).2.1 _ k

theorem letter (a : Raised b d y) (u : RealHead d) (k : e ∈ scanLetters y) :
    supportLeaves e ⊆ forests.directory (vals y) := by
  obtain ⟨⟨v,rfl⟩,s,_⟩ := R5ZRaiseNativeBT.native a u
  rw [← R5ZTreeSB.dir_names,vals_eq _ a.start]
  intro x m
  obtain ⟨z,j,t⟩ := R5ZTreeSB.mem_directory.mp m
  exact R5ZTreeSB.mem_directory.mpr ⟨_,letter_names s k (supplied a u k) j,t⟩

theorem upper (a : Raised b d y) (u : RealHead d) (k : e ∈ scanLetters y)
    (m : h ∈ Named.heads (tree e)) : bFace.Fin h := by
  have v := supplied a u k
  exact ⟨R5ZTreeSB.all_real v _ m,fun x j => directory a x
    (letter a u k ((R5ZTreeSB.support_iff v).mpr (.inr ⟨_,m,j⟩)))⟩

theorem tails (a : Raised b d y) (u : RealHead d) (k : e ∈ scanLetters y) :
    ∀ x ∈ Named.values (tree e), B.score x < R5Z.Cantor.Small.limit := by
  have v := supplied a u k
  apply (forest_ready.safe_directory (R5ZTreeBT.native_tree v)).mpr
  intro x m
  have t := letter a u k ((R5ZTreeSB.support_iff v).mpr (.inl m))
  obtain ⟨i,j,r,_⟩ := indexed (directory a) t
  exact ⟨i,j,r⟩

theorem smallTails (a : Raised b d y) (u : RealHead d) :
    Named.SmallTails B ((scanLetters y).map tree) := by
  intro x m
  obtain ⟨t,j,l⟩ := List.mem_flatMap.mp m
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp j
  exact tails a u k _ l

theorem change (a : Raised b d y) (u : RealHead d) (k : e ∈ scanLetters y)
    (m : x ∈ Named.values (tree e)) : ∃ z, forests.changeSmall Codec.words x = some z ∧
      Codec.words.changeSmall forests z = some x ∧ Y.score z = B.score x := by
  obtain ⟨v,rfl⟩ := R5ZTreeBT.native_tree (supplied a u k) _ m
  have t := tails a u k _ m
  rw [B.read] at t
  obtain ⟨z,i,l,r,_⟩ := Codec.forests_ok.change_value Codec.words_ok t
  exact ⟨_,i,r,by rw [Y.read,B.read,l]⟩

theorem padding (p : Supplied e) : Tree.empty ∈ Named.values (tree e) ∧
    forests.directory [Tree.empty] = [] ∧ forests.changeSmall Codec.words .empty = some [] ∧
    B.score Tree.empty < R5Z.Cantor.Small.limit := by
  have k : Tree.empty ∈ Named.values (tree e) := by
    rw [R5ZTreeBT.tree_eq p.1];exact List.mem_append_right _ (.head _)
  refine ⟨k,List.eq_nil_iff_forall_not_mem.mpr (fun _ => R5ZTreeSB.dir_empty),rfl,?_⟩
  have n : Codec.Native B [Tree.empty] := List.forall_mem_singleton.mpr (R5ZTreeBT.native_tree p _ k)
  exact (forest_ready.safe_directory n).mpr (fun _ h => (R5ZTreeSB.dir_empty h).elim) _ (.head _)
end R5ZRaiseTagsBT
