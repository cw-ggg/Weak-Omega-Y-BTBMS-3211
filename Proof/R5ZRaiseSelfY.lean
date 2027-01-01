import R5ZRaiseSelfYRemap
import R5ZRaiseSelfYReturn

/-! 同一换名在两头实际支撑之并上保序时，共同表读出的两个词也都保持字面相等。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok word_ready)
open R5Z.Letter (Word Blocks)
variable {w z u v : Word} {f : Word → Option Word}

theorem joint_natural (a : RealHead w) (b : RealHead u)
    (k : Increasing Y.score Y.score (fun x y => Used w f x y ∨ Used u f x y))
    (e : rename f w = some z) (g : rename f u = some v) :
    (common w u).translate (rename f) f = some (common z v) ∧
    reindex (book w) (common w u) = reindex (book z) (common z v) ∧
    reindex (book u) (common w u) = reindex (book v) (common z v) ∧
    joint w u = joint z v := by
  have l := R5ZRenameY.restrict (w:=w) (f:=f) k (fun _ _ => Or.inl)
  have r := R5ZRenameY.restrict (w:=u) (f:=f) k (fun _ _ => Or.inr)
  have c := (rename_test a l e).1
  have d := (rename_test b r g).1
  obtain ⟨_,p,_⟩ := R5ZRaiseGridY.read a
  obtain ⟨_,q,_⟩ := R5ZRaiseGridY.read b
  have h := (natural a l e p).1
  have t := (natural b r g q).1
  obtain ⟨hh,ho⟩ := Named.Books.translated.mp h
  obtain ⟨th,low⟩ := Named.Books.translated.mp t
  obtain ⟨so,sh⟩ := union a.1 b.1
  obtain ⟨do',dh⟩ := union c.1 d.1
  obtain ⟨i,j⟩ := extensions a.1 b.1
  obtain ⟨m,n⟩ := extensions c.1 d.1
  have tr : (common w u).translate (rename f) f = some (common z v) := by
    apply Named.Books.translated.mpr
    refine ⟨union_map hh th sh dh i.dst.high m.dst.high ?_,
      union_map ho low so do' i.dst.old.order m.dst.old.order ?_⟩
    · have walk {x y} (h : x ∈ (common w u).high) (s : rename f x = some y) :
          R5ZRenameY.Walk (fun l r => Used w f l r ∨ Used u f l r) [1,2] x y := by
        rcases (sh x).mp h with h|h
        · exact R5ZRenameY.walk ((directory a.1).2 _ h).1.1 k (fun _ _ v =>
            .inl ⟨(R5ZRaiseTagsY.support_book a).mpr (.inr ⟨_,h,v.1⟩),v.2⟩) s
        exact R5ZRenameY.walk ((directory b.1).2 _ h).1.1 k (fun _ _ v =>
          .inr ⟨(R5ZRaiseTagsY.support_book b).mpr (.inr ⟨_,h,v.1⟩),v.2⟩) s
      exact fun _ l _ r j _ _ p q => ((walk l p).order k (walk r q)).mp j
    have used {x y} (h : x ∈ (common w u).old) (s : f x = some y) : Used w f x y ∨ Used u f x y := by
      rcases (so x).mp h with h|h
      · exact .inl ⟨(R5ZRaiseTagsY.support_book a).mpr (.inl h),s⟩
      exact .inr ⟨(R5ZRaiseTagsY.support_book b).mpr (.inl h),s⟩
    intro x l y r j x' y' p q
    have cmp := k.lt (used l p) (used r q)
    have fx := k.fixed (used l p) (i.dst.old.fixed _ l)
    have fy := k.fixed (used r q) (i.dst.old.fixed _ r)
    simpa using (word_ready.lt _ _ fx fy).mpr (cmp.mp ((i.dst.old.rank _ l _ r).mp j))
  refine ⟨tr,reindex_natural h tr i m,reindex_natural t tr j n,?_⟩
  rw [joint_eq a b,joint_eq c d,remap_natural a l e i m tr,remap_natural b r g j n tr]

/-- 不预设任何升层或换名成功等式，只要求在实际普通支撑上有定义且保序。 -/
theorem promote_on (a : RealHead w) (k : Queries.On Y Y f (supportLeaves w)) :
    ∃ z bs, rename f w = some z ∧ RealHead z ∧
      (book w).old.mapM f = some (book z).old ∧
      (book w).high.mapM (rename f) = some (book z).high ∧
      (trees w).mapM (Named.mapAt (rename f) (words.rename f) w.length) = some (trees z) ∧
      prices w = prices z ∧ promote w = some (book w,bs) ∧ promote z = some (book z,bs) ∧
      demote (book w) bs = some w ∧ demote (book z) bs = some z := by
  obtain ⟨z,e,h,_⟩ := R5ZReletterY.law.run w a f k
  obtain ⟨_,_,_,_,s⟩ := stage a
  obtain ⟨_,_,p,_,r,_⟩ := R5ZRaisedInsideY.result s
  obtain ⟨l,q,t,j,g⟩ := natural a (R5ZReletterY.increasing k) e p
  obtain ⟨hi,lo⟩ := Named.Books.translated.mp l
  exact ⟨_,_,e,h,lo,hi,g.direct words_ok words_ok l (input a.1).depth,j.symm,p,q,r,t⟩

end R5ZRaiseSelfY
