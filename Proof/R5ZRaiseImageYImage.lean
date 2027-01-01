import R5ZRaiseImageYBook
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Cantor R5Z.Cantor.Codec
variable {u v w x : Word} {ds bs xs ys : Blocks}

/-- 每个实际叶都是有限下标的标签，下标可有缺口。 -/
def Tagged (bs : Blocks) := ∀ z ∈ R5ZRenameY.directory bs, ∃ i, z = words.tag i

theorem tagged (d : Dense (R5ZRenameY.directory bs)) : Tagged bs := by
  obtain ⟨n,h⟩ := d
  intro z k;rw [h] at k
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k;exact ⟨i,rfl⟩

theorem admitted (a : LettersOK bs) (k : Sorted bs) (d : Tagged bs) : bs = [] ∨ Admissible bs := by
  have s := finite_strict (ds:=bs) (fun _ m => R5ZYFirst.native_iff.mpr (a _ m)) k
    (fun _ m _ l => d _ (R5ZRenameY.directory_mem.mpr ⟨_,m,l⟩))
  cases bs with
  | nil => exact .inl rfl
  | cons => exact .inr (R5ZYFirst.admissible_iff.mpr ⟨a,k,s⟩)

theorem raw_inverse (a : LettersOK bs) (k : Sorted bs) :
    ∃ u, Upper u ∧ RealHead (4 :: u) ∧ (book (4 :: u)).high = [] ∧
      (book (4 :: u)).old = R5ZRenameY.directory bs ∧
      raisedRestore bs = base u ∧ raisedLetters (base u) = some bs ∧
      lifted (4 :: u) (names (4 :: u)) = base u ∧
      (prices (4 :: u) = some (names (4 :: u)) ↔ Dense (R5ZRenameY.directory bs)) := by
  obtain ⟨u,_,_,e,h,_⟩ := restored a k
  obtain ⟨y,z⟩ := books h
  have l := support a k e
  exact ⟨_,h,upper h,y,z.trans l,e,((read_iff a k).mpr e).2,lift_back h,by rw [prices_iff h,l]⟩

theorem dense_inverse (a : LettersOK bs) (k : Sorted bs) (d : Dense (R5ZRenameY.directory bs)) :
    ∃ u, Upper u ∧ RealHead (4 :: u) ∧ (book (4 :: u)).high = [] ∧
      (book (4 :: u)).old = R5ZRenameY.directory bs ∧ raisedRestore bs = base u ∧
      prices (4 :: u) = some (names (4 :: u)) ∧ lifted (4 :: u) (names (4 :: u)) = base u ∧
      promote (4 :: u) = some (book (4 :: u),bs) ∧ (bs = [] ∨ Admissible bs) ∧
      demote (book (4 :: u)) bs = some (4 :: u) := by
  obtain ⟨u,h,i,n,m,e,y,f,p⟩ := raw_inverse a k
  have q := p.mpr d
  have r : promote (4 :: u) = some (book (4 :: u),bs) := by
    simp only [promote,q,Option.bind_eq_bind,Option.bind_some,f,y];rfl
  obtain ⟨ds,g,j,z,_⟩ := plain i n
  obtain rfl := (Prod.mk.inj (Option.some.inj (r.symm.trans g))).2
  exact ⟨_,h,i,n,m,e,q,f,r,j,z⟩

theorem necessary (h : RealHead w) (n : (book w).high = []) (p : promote w = some (book w,bs)) :
    LettersOK bs ∧ Sorted bs ∧ Dense (R5ZRenameY.directory bs) := by
  obtain ⟨ys,u,v,xs,s⟩ := stage h
  obtain ⟨ds,g,f,_,_,_,l⟩ := charged_result s (plain_internal s n)
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans f))).2
  have a : LettersOK (topped v ds) := fun _ m => R5ZYFirst.native_iff.mp (l _ m).1
  have k := g.sorted (siblings s)
  refine ⟨a,k,?_⟩
  rw [←support a k g.exec.2,supportLeaves,s.values_eq]
  exact ⟨_,s.directory_eq⟩

theorem image_iff : (∃ w, RealHead w ∧ (book w).high = [] ∧ promote w = some (book w,bs)) ↔
    LettersOK bs ∧ Sorted bs ∧ Dense (R5ZRenameY.directory bs) := by
  constructor
  · rintro ⟨_,h,n,p⟩;exact necessary h n p
  rintro ⟨a,k,d⟩
  obtain ⟨_,_,h,n,_,_,_,_,p,_⟩ := dense_inverse a k d
  exact ⟨_,h,n,p⟩

theorem compressed_directory (a : LettersOK bs) (q : R5ZRenameY.compressAll bs = some ds) (y : LettersOK ds) :
    R5ZRenameY.directory ds = (List.range (R5ZRenameY.directory bs).length).map words.tag := by
  have l := Table.map_iff.mp q
  have v := (R5ZRenameY.directory_valid a).order
  have s : ((List.range (R5ZRenameY.directory bs).length).map words.tag).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun l => word_ready.tag_order l)
  apply (R5ZRenameY.directory_valid y).order.eq_of_mem_iff s
  intro x
  rw [R5ZRenameY.directory_mem,List.mem_map]
  constructor
  · rintro ⟨w,m,b⟩
    obtain ⟨z,j,k⟩ := Table.memberRight l m
    obtain ⟨_,_,r⟩ := ((renamed (a _ j) (R5ZRenameY.lower_restrict a j) k).2.2.2.2.1 x).mp b
    obtain ⟨i,p,rfl⟩ := Option.map_eq_some_iff.mp r
    exact ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp ((Table.lookup v).mp p)).choose,rfl⟩
  rintro ⟨i,h,rfl⟩
  have k := List.mem_range.mp h
  obtain ⟨z,m,b⟩ := R5ZRenameY.directory_mem.mp (List.getElem_mem k)
  obtain ⟨w,j,r⟩ := Table.memberLeft l m
  refine ⟨w,j,((renamed (a _ m) (R5ZRenameY.lower_restrict a m) r).2.2.2.2.1 _).mpr ⟨_,b,?_⟩⟩
  rw [low,(Table.lookup v).mpr (List.getElem?_eq_getElem k)];rfl

theorem compressed_inverse (a : LettersOK bs) (k : Sorted bs) :
    ∃ ds u, R5ZRenameY.compressAll bs = some ds ∧
      ds.mapM (R5ZZoneYRun.rename (words.high (R5ZRenameY.directory bs))) = some bs ∧
      R5ZRenameY.directory ds = (List.range (R5ZRenameY.directory bs).length).map words.tag ∧
      (ds = [] ∨ Admissible ds) ∧ Upper u ∧ RealHead (4 :: u) ∧ (book (4 :: u)).high = [] ∧
      raisedRestore ds = base u ∧ promote (4 :: u) = some (book (4 :: u),ds) ∧
      demote (book (4 :: u)) ds = some (4 :: u) := by
  obtain ⟨ds,r,h,s,b⟩ : ∃ ds, R5ZRenameY.compressAll bs = some ds ∧ LettersOK ds ∧ Sorted ds ∧
      ds.mapM (R5ZZoneYRun.rename (words.high (R5ZRenameY.directory bs))) = some bs := by
    by_cases z : bs = []
    · subst bs;exact ⟨[],rfl,a,k,rfl⟩
    obtain ⟨ds,r,p,s,_,_,_,_,b⟩ := R5ZRenameYFull.compressed_letters a k z
    exact ⟨_,r,fun _ m => R5ZYZone.domain.mp (p _ m),s,b⟩
  have t := compressed_directory a r h
  obtain ⟨u,z,g,e,_,f,_,_,q,j,y⟩ := dense_inverse h s ⟨_,t⟩
  exact ⟨_,_,r,b,t,j,z,g,e,f,q,y⟩
end R5ZRaiseImageY
