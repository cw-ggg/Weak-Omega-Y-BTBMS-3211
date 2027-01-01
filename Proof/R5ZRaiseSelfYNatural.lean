import R5ZRaiseSelfYInstall

/-! 换名后自有表只改内容。各册中的位置、价格列、上层字母列不动。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)
open R5ZRenameY (Walk)
open R5ZRaiseHighY (Tables)
variable {w z u v : Word} {bs xs ys : Blocks} {c : Books} {f : Word → Option Word}

theorem translate (a : RealHead w) (k : Increasing Y.score Y.score (Used w f))
    (e : rename f w = some z) : ∃ c, (book w).translate (rename f) f = some c ∧
      Tables c ∧ Corresponds (Used w f) (book w) c := by
  have total := rename_defined.mp ⟨_,e⟩
  have old {x} (m : x ∈ (book w).old) := (R5ZRaiseTagsY.support_book a).mpr (.inl m)
  have high {h} (m : h ∈ (book w).high) : supportLeaves h ⊆ supportLeaves w :=
    fun _ n => (R5ZRaiseTagsY.support_book a).mpr (.inr ⟨_,m,n⟩)
  obtain ⟨lo,g⟩ := Table.map_all.mpr (fun _ m => total _ (old m))
  obtain ⟨hi,h⟩ := (Table.map_all (f:=rename f) (xs:=(book w).high)).mpr
    (fun _ m => rename_defined.mpr (fun _ n => total _ (high m n)))
  let c : Books := ⟨hi,lo⟩
  have p : (book w).translate (rename f) f = some c := Named.Books.translated.mpr ⟨h,g⟩
  have src : Tables (book w) := ⟨(directory a.1).1.valid,(directory a.1).1.high_order,
    fun _ m => ((directory a.1).2 _ m).1⟩
  have walk {x y} (m : x ∈ (book w).high) (r : rename f x = some y) :=
    R5ZRenameY.walk (src.real _ m).1 k (fun _ _ l => ⟨high m l.1,l.2⟩) r
  have fixed {x y} (m : x ∈ (book w).old) (r : f x = some y) := k.fixed ⟨old m,r⟩ (src.old.fixed _ m)
  have respect : Named.Respect Y (rename f) f (book w) := by
    refine ⟨fun _ m _ n l _ _ i j => ((walk m i).order k (walk n j)).mp l,?_,fun _ m _ => fixed m⟩
    intro x m y n l u v i j
    have cmp := (word_ready.lt u v (fixed m i) (fixed n j)).mpr
      ((k.lt ⟨old m,i⟩ ⟨old n,j⟩).mp ((src.old.rank _ m _ n).mp l))
    simpa using cmp
  have r := respect.replacement word_ready src.old src.high p
  refine ⟨_,p,⟨r.newOld,r.newHigh,?_⟩,r,?_,?_⟩
  · intro y m
    obtain ⟨x,n,j⟩ := Table.memberRight (Table.map_iff.mp h) m
    exact (R5ZRenameYFull.real (src.real _ n) (R5ZRenameY.restrict k (fun _ _ l => ⟨high n l.1,l.2⟩)) j).1
  · obtain ⟨l,t⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
    exact List.forall₂_iff_get.mpr ⟨l,fun i s u => ⟨old (List.getElem_mem s),t i s u⟩⟩
  obtain ⟨l,t⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp h)
  exact List.forall₂_iff_get.mpr ⟨l,fun i s u => walk (List.getElem_mem s) (t i s u)⟩

theorem natural (a : RealHead w) (k : Increasing Y.score Y.score (Used w f)) (e : rename f w = some z)
    (p : promote w = some (book w,bs)) : (book w).translate (rename f) f = some (book z) ∧
      promote z = some (book z,bs) ∧ demote (book z) bs = some z ∧
      prices z = prices w ∧ Named.Equivalent words Y words Y (book w) (book z) (trees w) (trees z) := by
  obtain ⟨c,j,o,r⟩ := translate a k e
  obtain ⟨_,_,_,_,s⟩ := stage a
  obtain ⟨_,frame,m,l,_⟩ := R5ZRaisedInsideY.result s
  obtain rfl := (Prod.mk.inj (Option.some.inj (m.symm.trans p))).2
  obtain ⟨_,d,q⟩ := r.install o s l frame.exec.2
  obtain rfl := R5ZRaiseJointY.unique k q (R5ZRenameY.walk a.1 k (fun _ _ => id) e)
  obtain ⟨i,g,_,full,_⟩ := R5ZRaiseHighY.image_iff.mp ⟨_,a,p⟩
  change R5ZRenameY.directory _ =
    (List.range ((book w).old.length + (book w).high.length)).map words.tag at full
  rw [r.tables.sizes,r.tables.counts] at full
  obtain ⟨_,t,_⟩ := R5ZRaiseHighY.construct i g o full
  obtain rfl := Option.some.inj (t.inverse.symm.trans d)
  obtain ⟨_,_,b,_,_,price,read,_⟩ := t.trace
  have same := List.append_cancel_left (as:=anchor) (b.symm.trans frame.exec.2)
  rw [same,s.values_eq] at price read
  obtain ⟨_,h,eq⟩ := r.decode s
  obtain rfl := Option.some.inj (h.symm.trans read)
  rw [t.actual];exact ⟨j,t.forward,d,price.trans s.price.symm,eq⟩

end R5ZRaiseSelfY
