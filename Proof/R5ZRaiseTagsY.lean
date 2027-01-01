import R5ZRaiseTagsYWord
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseTagsY
open R5Z R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF R5ZZoneYRun R5ZTreeY R5ZYZone
open R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop
variable {u v w d x z : Word} {ys xs ds bs : Blocks} {j : ℕ}

theorem alignment (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v)) :
    Codec.words.directory ((topped v ds).flatMap names) = Codec.words.directory ys := by
  apply List.Pairwise.eq_of_mem_iff (Table.sorted _) (Table.sorted _)
  intro z
  change z ∈ Codec.words.directory ((topped v ds).flatMap names) ↔ z ∈ Codec.words.directory ys
  simp only [member_directory,price_mem a f i]

theorem upper_support (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v)) :
    z ∈ (topped v ds).flatMap supportLeaves ↔
      ∃ j < (book w).old.length + (book w).high.length, z = Codec.words.tag j := by
  have h : z ∈ Codec.words.directory ((topped v ds).flatMap names) ↔
      z ∈ (topped v ds).flatMap supportLeaves := dir_flat.trans List.mem_flatMap.symm
  rw [←h,alignment a f i,a.directory_eq,List.mem_map]
  simp only [List.mem_range,eq_comm]

theorem used (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v)) :
    Codec.words.tag j ∈ (topped v ds).flatMap supportLeaves ↔
    j < (book w).old.length + (book w).high.length := by
  rw [upper_support a f i]
  constructor
  · rintro ⟨k,b,e⟩;rwa [Codec.words_ok.tag_inj e]
  exact fun k => ⟨_,k,rfl⟩

/-- 式 (4) 按真实两表位置读回。原始旧名不要求稠密。 -/
theorem recover_support (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v)) :
    z ∈ supportLeaves w ↔
      (∃ j, (book w).old[j]? = some z ∧ Codec.words.tag j ∈ (topped v ds).flatMap supportLeaves) ∨
      ∃ j h, (book w).high[j]? = some h ∧ z ∈ supportLeaves h ∧
        Codec.words.tag ((book w).old.length + j) ∈ (topped v ds).flatMap supportLeaves := by
  rw [support_book a.head]
  constructor
  · rintro (m|⟨h,m,l⟩)
    · have y := List.getElem?_idxOf m
      exact .inl ⟨_,y,(used a f i).mpr ((List.idxOf_lt_length_iff.mpr m).trans_le (Nat.le_add_right _ _))⟩
    exact .inr ⟨_,_,List.getElem?_idxOf m,l,(used a f i).mpr (Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr m) _)⟩
  rintro (⟨_,m,_⟩|⟨_,_,m,l,_⟩)
  · exact .inl (List.mem_of_getElem? m)
  exact .inr ⟨_,List.mem_of_getElem? m,l⟩

theorem upper_tree (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v))
    (m : d ∈ topped v ds) :
    R5ZYFirst.Native d ∧ (∀ h ∈ Named.heads (tree d), yFace.Fin h) ∧
    (∀ y ∈ Named.values (tree d), Y.score y < Small.limit) := by
  have b := f.native (fun _ => i) d m
  refine ⟨b,finite_tree b ?_⟩
  intro z k
  obtain ⟨j,_,e⟩ := (upper_support a f i).mp (List.mem_flatMap.mpr ⟨_,m,k⟩)
  exact ⟨j,e⟩

theorem promoted (a : Stage w u v ys xs) (i : Internal (4 :: u))
    (p : promote w = some (book w,bs)) :
    Codec.words.directory (bs.flatMap names) = Codec.words.directory ys ∧
    (∀ z, z ∈ bs.flatMap supportLeaves ↔
      ∃ j < (book w).old.length + (book w).high.length, z = Codec.words.tag j) ∧
    ∀ d ∈ bs, R5ZYFirst.Native d ∧ (∀ h ∈ Named.heads (tree d), yFace.Fin h) ∧
      ∀ y ∈ Named.values (tree d), Y.score y < Small.limit := by
  obtain ⟨ds,f,e,_⟩ := charged_result a i
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans e))).2
  have b := (charged_cap a i).1
  exact ⟨alignment a f b,fun _ => upper_support a f b,fun _ m => upper_tree a f b m⟩

theorem promote_finite (h : yFace.Fin w) (a : Stage w u v ys xs) (i : Internal (4 :: u)) :
    ∃ bs, promote w = some (book w,bs) ∧
    (∀ z ∈ (book w).old, ∃ j, z = Codec.words.tag j ∧ Codec.words.index z = some j) ∧
    (∀ x ∈ (book w).high, yFace.Fin x ∧ x < w ∧ x.length < w.length) ∧
    Codec.words.directory (bs.flatMap names) =
      (List.range ((book w).old.length + (book w).high.length)).map Codec.words.tag ∧
    ∀ d ∈ bs, R5ZYFirst.Native d ∧ (∀ x ∈ Named.heads (tree d), yFace.Fin x) ∧
      ∀ y ∈ Named.values (tree d), Y.score y < Small.limit := by
  obtain ⟨bs,p,_⟩ := R5ZRaiseGridY.read h.1
  obtain ⟨e,_,t⟩ := promoted a i p
  exact ⟨bs,p,fun _ m => old h m,fun _ m => high h m,e.trans a.directory_eq,t⟩

/-- 用原生序位刻画有限域。只检查后缀的 finiteIndex 不能充当域定义。 -/
theorem native_iff (a : RealHead w) : yFace.Fin w ↔
    ∀ z ∈ supportLeaves w, Y.score z < Small.limit := by
  constructor
  · intro f z m
    obtain ⟨j,rfl⟩ := f.2 z m
    change Y.score (Codec.words.tag j) < Small.limit
    rw [Codec.words_ok.tag];exact (Small.range (Small.epsilon _)).mp ⟨_,rfl⟩
  intro b
  refine ⟨a,fun z m => ?_⟩
  have fix := R5ZTreeSY.fixed (R5ZYFirst.native_iff.mpr a.1) z m
  obtain ⟨_,e⟩ := (Small.exactY fix).mpr (b _ m)
  obtain ⟨j,k,_⟩ := Small.move_iff.mp e
  exact ⟨j,k⟩

theorem native_old (a : yFace.Fin w) (m : z ∈ (book w).old) : Y.score z < Small.limit ∧
    ∃ j, Small.indexY z = some j ∧ Codec.words.moveSmall Codec.forests z = some (Codec.forests.tag j) := by
  obtain ⟨j,rfl,_⟩ := old a m
  exact ⟨(native_iff a.1).mp a _ ((support_book a.1).mpr (.inl m)),j,Small.readY _,Codec.words_ok.move_tag _ _⟩

theorem tail_leaf (a : Stage w u v ys xs) (i : Internal (4 :: u))
    (p : promote w = some (book w,bs)) (m : d ∈ bs) (k : x ∈ Named.values (tree d))
    (l : z ∈ leaves (Codec.words.read x).term) : Y.score z < Small.limit ∧
    ∃ j < (book w).old.length + (book w).high.length, Small.indexY z = some j ∧
      Codec.words.moveSmall Codec.forests z = some (Codec.forests.tag j) := by
  obtain ⟨_,b,t⟩ := promoted a i p
  have h := R5ZTreeSY.values_subset (t d m).1 (member_directory.mpr ⟨_,k,l⟩)
  obtain ⟨j,y,rfl⟩ := (b z).mp (List.mem_flatMap.mpr ⟨_,m,h⟩)
  rw [Codec.words_ok.tag]
  exact ⟨(Small.range (Small.epsilon _)).mp ⟨_,rfl⟩,j,y,Small.readY _,Codec.words_ok.move_tag _ _⟩
end R5ZRaiseTagsY
