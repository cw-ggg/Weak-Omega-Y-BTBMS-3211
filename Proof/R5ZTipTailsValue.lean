import R5ZTipTailsIndex

/-! 普通尾的原生读写。`Label` 的预算随本侧读法而定，唯一的是 `term`。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open R5Z.Cantor.Small (Label limit score)
open R5ZTipStruct (fresh)
variable {α β : Type} {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
  {x : α} {y : β} {t : Label}

def Tail (N : Names α) (x : α) : Prop := ∃ a : N.point, N.raw a = x ∧ N.rank a < limit

theorem encode (p : C.Correct N) (h : Tail N x) :
    ∃ t, C.labels x = some t ∧ C.Encoded x t ∧ C.build t = some x ∧
      Normal score t.term ∧ val score t.term = N.score x := by
  obtain ⟨a,rfl,l⟩ := h
  obtain ⟨u,e,k,v,r⟩ := p.integer l
  exact ⟨u,e,k,p.build_tag k,v,r.trans (N.read _).symm⟩

theorem decode (p : C.Correct N) (h : Normal score t.term) :
    ∃ x, C.build t = some x ∧ Tail N x ∧ C.Encoded x t ∧ N.score x = val score t.term ∧
      ∃ u, C.labels x = some u ∧ u.term = t.term := by
  obtain ⟨a,e,r,k⟩ := p.realize h
  exact ⟨_,e,⟨_,rfl,p.small k⟩,k,(N.read _).trans r,p.decoded k⟩

theorem leaf_list {u : Form ℕ} {s : Form α}
    (h : Across (fun i z => z = C.tag i) u s) : leaves s = (leaves u).map C.tag := by
  induction h with
  | empty => rfl
  | entry h => cases h; rfl
  | join _ _ a b => simp only [leaves,List.map_append] at *; rw [a,b]

theorem domain (p : C.Correct N) (a : N.point) :
    Tail N (N.raw a) ↔ Tagged C (leaves (C.read (N.raw a)).term) := by
  constructor
  · rintro ⟨b,e,l⟩ x m
    obtain rfl := N.inject e
    obtain ⟨i,k,_⟩ := (p.safe _).mp l _ m
    exact ⟨i,k⟩
  intro h
  refine ⟨_,rfl,(p.safe _).mpr ?_⟩
  intro x m
  obtain ⟨i,rfl⟩ := h x m
  exact ⟨_,rfl,p.index i⟩

theorem move_leaf (p : C.Correct N) (q : D.Correct M) (h : Tail N x)
    {z : α} (m : z ∈ leaves (C.read x).term) :
    ∃ i, z = C.tag i ∧ C.index z = some i ∧ C.moveSmall D z = some (D.tag i) ∧
      D.moveSmall C (D.tag i) = some z ∧ N.score z = M.score (D.tag i) := by
  obtain ⟨a,rfl,l⟩ := h
  obtain ⟨i,rfl,e⟩ := (p.safe _).mp l _ m
  exact ⟨i,rfl,e,p.move_tag _ _,q.move_tag _ _,(p.tag i).trans (q.tag i).symm⟩

variable [LinearOrder α] [LinearOrder β]

theorem singleton_mem (C : Codec α) (x z : α) :
    z ∈ C.directory [x] ↔ z ∈ leaves (C.read x).term := by
  simp [Codec.directory,Table.inside]

theorem dictionary (p : C.Ready N) (h : Tail N x) : Tagged C (C.directory [x]) := by
  obtain ⟨a,rfl,l⟩ := h
  exact fun z m => (domain p.toCorrect a).mp ⟨_,rfl,l⟩ z ((singleton_mem _ _ _).mp m)

theorem indices (p : C.Ready N) (h : Tail N x) (e : C.Encoded x t) (i : ℕ) :
    i ∈ (C.directory [x]).filterMap C.index ↔ i ∈ leaves t.term := by
  rw [index_mem p.toCorrect (dictionary p h),singleton_mem,leaf_list e,
    List.mem_map_of_injective p.toCorrect.tag_inj]

theorem value_width (p : C.Ready N) (h : Tail N x) (e : C.Encoded x t) :
    C.resolveWidth [x] = some (fresh (leaves t.term)) := by
  rw [Codec.resolveWidth,width p.toCorrect (dictionary p h),R5ZTipStruct.fresh_eq (indices p h e)]

/-- 同一有序表，保留重复值。字典去重，`leaf_list` 则保留叶的出现次数。 -/
theorem change (p : C.Ready N) (q : D.Ready M) (h : Tail N x) :
    ∃ y, C.changeSmall D x = some y ∧ D.changeSmall C y = some x ∧
      Tail M y ∧ M.score y = N.score x ∧
      (C.directory [x]).mapM (C.moveSmall D) = some (D.directory [y]) ∧
      (C.directory [x]).filterMap C.index = (D.directory [y]).filterMap D.index ∧
      C.resolveWidth [x] = D.resolveWidth [y] ∧
      ∃ t u, C.labels x = some t ∧ D.labels y = some u ∧ u.term = t.term ∧
        C.build t = some x ∧ D.build t = some y ∧
        leaves (C.read x).term = (leaves t.term).map C.tag ∧
        leaves (D.read y).term = (leaves t.term).map D.tag := by
  obtain ⟨t,e,k,b,n,r⟩ := encode p.toCorrect h
  obtain ⟨y,d,l,g,v,u,f,a⟩ := decode q.toCorrect n
  obtain ⟨c,rfl,_⟩ := id h
  obtain ⟨w,rfl,_⟩ := id l
  have m := (move_iff p q (dictionary p h) (dictionary q l) (Table.sorted _) (Table.sorted _)).mpr
    (fun i => by rw [singleton_mem,singleton_mem,leaf_list k,leaf_list g,
      List.mem_map_of_injective p.toCorrect.tag_inj,List.mem_map_of_injective q.toCorrect.tag_inj])
  obtain ⟨_,_,i,j⟩ := move_indices p.toCorrect q.toCorrect (dictionary p h) m
  exact ⟨_,p.toCorrect.materialize q.toCorrect k g,q.toCorrect.materialize p.toCorrect g k,
    l,v.trans r,m,i,j,t,u,e,f,a,b,d,leaf_list k,leaf_list g⟩

variable {xs : List α} {ys : List β}

theorem batch_mem (C : Codec α) (xs : List α) (z : α) :
    z ∈ C.directory xs ↔ ∃ x ∈ xs, z ∈ C.directory [x] := by
  simp only [singleton_mem]
  simp only [Codec.directory,Table.inside,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,v⟩; exact ⟨x,m,v⟩
  rintro ⟨x,m,v⟩; exact ⟨_,⟨x,m,rfl⟩,v⟩

theorem batch_domain (p : C.Ready N) (n : Codec.Native N xs) :
    (∀ x ∈ xs, Tail N x) ↔ Tagged C (C.directory xs) := by
  constructor
  · intro h z m
    obtain ⟨x,v,k⟩ := (batch_mem _ _ _).mp m
    exact dictionary p (h x v) _ k
  intro h x m
  obtain ⟨a,rfl⟩ := n x m
  exact (domain p.toCorrect a).mpr fun z v => h z
    ((batch_mem _ _ _).mpr ⟨_,m,(singleton_mem _ _ _).mpr v⟩)

theorem batch_tags (p : C.Ready N) (h : ∀ x ∈ xs, Tail N x) : Tagged C (C.directory xs) := by
  apply (batch_domain p ?_).mp h
  intro x m
  obtain ⟨a,e,_⟩ := h x m
  exact ⟨a,e⟩

theorem batch_leaves (p : C.Ready N) (h : ∀ x ∈ xs, Tail N x) (i : ℕ) :
    i ∈ xs.flatMap (fun x => (C.directory [x]).filterMap C.index) ↔ C.tag i ∈ C.directory xs := by
  rw [List.mem_flatMap,batch_mem]
  exact exists_congr fun x => and_congr_right fun m => index_mem p.toCorrect (dictionary p (h x m)) i

theorem batch_width (p : C.Ready N) (h : ∀ x ∈ xs, Tail N x) :
    C.resolveWidth xs = some (fresh (xs.flatMap (fun x => (C.directory [x]).filterMap C.index))) := by
  rw [Codec.resolveWidth,width p.toCorrect (batch_tags p h)]
  exact congrArg some (R5ZTipStruct.fresh_eq fun i =>
    (index_mem p.toCorrect (batch_tags p h) i).trans (batch_leaves p h i).symm)

/-- 将整个批次的有限值换侧。只需本侧原生性及本侧字典有效。 -/
theorem batch_change (p : C.Ready N) (q : D.Ready M) (n : Codec.Native N xs)
    (h : Tagged C (C.directory xs)) :
    ∃ ys, xs.mapM (C.changeSmall D) = some ys ∧ ys.mapM (D.changeSmall C) = some xs ∧
      (∀ y ∈ ys, Tail M y) ∧ (C.directory xs).mapM (C.moveSmall D) = some (D.directory ys) ∧
      (D.directory ys).mapM (D.moveSmall C) = some (C.directory xs) ∧
      (C.directory xs).filterMap C.index = (D.directory ys).filterMap D.index ∧
      C.resolveWidth xs = D.resolveWidth ys := by
  have small := (batch_domain p n).mpr h
  obtain ⟨ys,e⟩ := (Table.map_all (f := C.changeSmall D) (xs := xs)).mpr (by
    intro x m; obtain ⟨y,a,_⟩ := change p q (small x m); exact ⟨y,a⟩)
  have pair {x y} (m : x ∈ xs) (g : C.changeSmall D x = some y) :
      D.changeSmall C y = some x ∧ Tail M y ∧ ∀ i, C.tag i ∈ C.directory [x] ↔ D.tag i ∈ D.directory [y] := by
    obtain ⟨z,a,b,c,_,k,_⟩ := change p q (small x m)
    obtain rfl := Option.some.inj (a.symm.trans g)
    exact ⟨b,c,(move_iff p q (dictionary p (small x m)) (dictionary q c)
      (Table.sorted _) (Table.sorted _)).mp k⟩
  have tgt : ∀ y ∈ ys, Tail M y := by
    intro y v
    obtain ⟨x,m,g⟩ := Table.memberRight (Table.map_iff.mp e) v
    exact (pair m g).2.1
  have k := (move_iff p q h (batch_tags q tgt) (Table.sorted _) (Table.sorted _)).mpr (by
    intro i
    rw [batch_mem,batch_mem]
    constructor
    · rintro ⟨x,m,v⟩
      obtain ⟨y,l,g⟩ := Table.memberLeft (Table.map_iff.mp e) m
      exact ⟨y,l,((pair m g).2.2 i).mp v⟩
    rintro ⟨y,l,v⟩
    obtain ⟨x,m,g⟩ := Table.memberRight (Table.map_iff.mp e) l
    exact ⟨x,m,((pair m g).2.2 i).mpr v⟩)
  obtain ⟨_,r,a,b⟩ := move_indices p.toCorrect q.toCorrect h k
  exact ⟨ys,e,Table.reverse_map e (fun _ m _ g => (pair m g).1),tgt,k,r,a,b⟩

end R5ZTipTails
