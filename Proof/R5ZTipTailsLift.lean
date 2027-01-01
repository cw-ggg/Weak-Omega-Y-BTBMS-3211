import R5ZTipTailsResolve
import R5ZCantorLiftNative
import R5ZRaiseTagsBTUpper
import R5ZRaiseTagsYBook
import R5ZStableYRank

/-! 非稳定分支的实际 `transfer`。旧名和树尾自动成功，失败只可能来自被调头。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open Named (Books values heads)
open R5ZHeadWF (yFace bFace)
open R5Z.Cantor.Codec (words forests word_ready forest_ready)
open LiftRun (yRun bRun)
open Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 1600000
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {N : Names α} {M : Names β}
  {book : Books α α} {w : List α} {f : α → Option β}

theorem transfer_domain (c : A.site.c.Ready N) (d : D.site.c.Ready M)
    (o : Tagged A.site.c book.old)
    (l : ∀ e ∈ w, (A.site.tree e).height ≤ A.site.size e)
    (v : ∀ e ∈ w, ∀ x ∈ values (A.site.tree e), Tail N x) :
    (∃ y, A.transfer D f book w = some y) ↔ ∀ h, A.Calls book w h → ∃ z, f h = some z := by
  have u (e : α) (m : e ∈ w) : (∃ y, A.finite D f e = some y) ↔
      ∀ h ∈ heads (A.site.tree e), ∃ z, f h = some z := by
    have i : ∀ x ∈ values (A.site.tree e), ∃ y, A.site.c.changeSmall D.site.c x = some y := by
      intro x j; obtain ⟨_,k,_⟩ := change c d (v e m x j); exact ⟨_,k⟩
    simp only [LiftRun.finite,Option.map_eq_some_iff]
    rw [exists_comm]; simp
    exact (Named.map_domain (f := f) (l e m)).trans (and_iff_left i)
  simp only [LiftRun.transfer,move_list c.toCorrect D.site.c o,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,hs,k,ts,r,_⟩ h (p|⟨e,m,i⟩)
    · exact Table.map_all.mp ⟨_,k⟩ h p
    exact (u e m).mp (Table.map_all.mp ⟨_,r⟩ e m) _ i
  intro run
  obtain ⟨hs,k⟩ := (Table.map_all (f := f) (xs := book.high)).mpr (fun h m => run h (.inl m))
  obtain ⟨ts,r⟩ := (Table.map_all (f := A.finite D f) (xs := w)).mpr
    (fun e m => (u e m).mpr fun h i => run h (.inr ⟨e,m,i⟩))
  exact ⟨_,hs,k,ts,r,rfl⟩

/-- 只要这一层返回，目标旧名的整列及其反算就已确定。 -/
theorem transfer_old (c : A.site.c.Ready N) (d : D.site.c.Ready M) (o : Tagged A.site.c book.old)
    {out : Books β β × List β} (e : A.transfer D f book w = some out) :
    out.1.old = (book.old.filterMap A.site.c.index).map D.site.c.tag ∧
    out.1.old.mapM (D.site.c.moveSmall A.site.c) = some book.old ∧
    A.site.c.width book.old = D.site.c.width out.1.old := by
  simp only [LiftRun.transfer,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨ys,k,_,_,_,_,rfl⟩ := e
  obtain ⟨_,r,_,j⟩ := move_indices c.toCorrect d.toCorrect o k
  exact ⟨Option.some.inj (k.symm.trans (move_list c.toCorrect _ o)),r,j⟩

/-- 实际普通头无需可读性附加前提。 -/
theorem liftB {h : Forest} (v : bFace.Fin h) :
    ∃ bs, bRun.raise h = some (R5ZTreeBT.book h,bs) ∧
      Tagged forests (R5ZTreeBT.book h).old ∧
      (∀ e ∈ bs, ∀ x ∈ values (R5ZTreeBT.tree e), Tail B x) ∧
      (∀ k, bRun.Calls (R5ZTreeBT.book h) bs k → bFace.Fin k) ∧
      ∀ g : Heads.Backward, (∃ out, bRun.transfer yRun g (R5ZTreeBT.book h) bs = some out) ↔
        ∀ k, bRun.Calls (R5ZTreeBT.book h) bs k → ∃ y, g k = some y := by
  obtain ⟨y,e,r⟩ := R5ZRaisedBT.raise v.1.1
  let bs := R5ZFan.scanLetters y
  have tails : ∀ d ∈ bs, ∀ x ∈ values (R5ZTreeBT.tree d), Tail B x := by
    intro d k x m
    obtain ⟨u,t⟩ := R5ZTreeBT.native_tree (R5ZRaiseTagsBT.supplied r v.1 k) _ m
    exact ⟨u,t,by rw [← B.read,t]; exact R5ZRaiseTagsBT.tails r v.1 k _ m⟩
  refine ⟨bs,?_,R5ZRaiseTagsBT.old v,tails,?_,?_⟩
  · change LiftRun.upB h = _
    rw [LiftRun.upB,R5ZRaisedBT.word,e]; rfl
  · rintro k (m|⟨d,t,l⟩)
    · exact R5ZRaiseTagsBT.high v m
    exact R5ZRaiseTagsBT.upper r v.1 t l
  intro g
  exact transfer_domain (A := bRun) (D := yRun) forest_ready word_ready (R5ZRaiseTagsBT.old v)
    (fun _ k => R5ZTreeSB.height_mu (R5ZRaiseTagsBT.supplied r v.1 k)) tails

/-- 弱侧所有有限入口的旧名整列，包括任意缺口。 -/
theorem oldY {h : Word} (v : yFace.Fin h) :
    Tagged words (R5ZRaisedY.book h).old ∧
    ∃ ys, (R5ZRaisedY.book h).old.mapM (words.moveSmall forests) = some ys ∧
      ys.mapM (forests.moveSmall words) = some (R5ZRaisedY.book h).old ∧
      (R5ZRaisedY.book h).old.filterMap words.index = ys.filterMap forests.index ∧
      words.width (R5ZRaisedY.book h).old = forests.width ys := by
  have k : Tagged words (R5ZRaisedY.book h).old := by
    intro x m; obtain ⟨i,e,_⟩ := R5ZRaiseTagsY.old v m; exact ⟨i,e⟩
  have r := move_list word_ready.toCorrect forests k
  exact ⟨k,_,r,(move_indices word_ready.toCorrect forest_ready.toCorrect k r).2⟩

open R5Z.Letter (addCap)
open R5ZRaisedY (topped cap)
open R5ZZoneYRun (names supportLeaves)

/-- 对实际读得的上层字母，逐个证明每片支撑都落在带电表内。
    首块可能吞并帽，此处只用单向包含，不用整个带电词的内部性。 -/
theorem upperY {h : Word} {bs : List Word} (v : yFace.Fin h)
    (e : R5ZRaisedY.promote h = some (R5ZRaisedY.book h,bs)) (i : R5ZTreeY.LettersOK bs) :
    ∀ d ∈ bs, ∀ z ∈ supportLeaves d,
      ∃ j < (R5ZRaisedY.book h).old.length + (R5ZRaisedY.book h).high.length, z = words.tag j := by
  obtain ⟨u,t,ys,xs,ds,s,p,rfl⟩ := R5ZStableY.reading v.1 e i
  have sub : topped t ds ⊆ cap t :: ds := by
    rw [topped]; split
    · exact List.subset_cons_of_subset _ (List.Subset.refl _)
    cases ds with
    | nil => simp [addCap]
    | cons => rw [addCap]; split <;> simp
  intro d m z k
  obtain ⟨x,a,b⟩ := R5ZZoneYRun.member_directory.mp k
  have l : x ∈ ys := by
    rw [← s.values_eq,(R5ZStableY.upper_split s p).1,← List.flatMap_cons]
    exact List.mem_flatMap.mpr ⟨_,sub m,a⟩
  have j : z ∈ words.directory ys := R5ZZoneYRun.member_directory.mpr ⟨_,l,b⟩
  rw [s.directory_eq] at j
  obtain ⟨r,w,f⟩ := List.mem_map.mp j
  exact ⟨r,List.mem_range.mp w,f.symm⟩

theorem liftY_read {h : Word} {bs : List Word} (v : yFace.Fin h)
    (e : R5ZRaisedY.promote h = some (R5ZRaisedY.book h,bs)) (i : R5ZTreeY.LettersOK bs) :
      (∀ e ∈ bs, ∀ x ∈ values (R5ZTreeY.tree e), Tail Y x) ∧
      (∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → yFace.Fin k) ∧
      ∀ g : Heads.Forward, (∃ out, yRun.transfer bRun g (R5ZRaisedY.book h) bs = some out) ↔
        ∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → ∃ y, g k = some y := by
  have t (d) (k : d ∈ bs) := by
    have u := R5ZYFirst.native_iff.mpr (i d k)
    have tags : Tagged words (supportLeaves d) := by
      intro z m; obtain ⟨r,_,f⟩ := upperY v e i _ k z m; exact ⟨r,f⟩
    exact And.intro u (R5ZRaiseTagsY.finite_tree u tags)
  have tails : ∀ d ∈ bs, ∀ x ∈ values (R5ZTreeY.tree d), Tail Y x := by
    intro d k x m
    obtain ⟨a,b⟩ := (Site.weak_source.good d (t d k).1).native x
      (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,m⟩)
    exact ⟨a,b,by rw [← Y.read,b]; exact (t d k).2.2 x m⟩
  refine ⟨tails,?_,?_⟩
  · rintro k (m|⟨d,w,l⟩)
    · exact (R5ZRaiseTagsY.high v m).1
    exact (t d w).2.1 k l
  intro g
  exact transfer_domain (A := yRun) (D := bRun) word_ready forest_ready (oldY v).1
    (fun d k => Site.weak_source.height_le (t d k).1) tails

theorem liftY {h u t : Word} {ys xs : List Word} (v : yFace.Fin h)
    (s : R5ZRaisedY.Stage h u t ys xs) (i : R5ZYZone.Internal (4 :: u)) :
    ∃ bs, yRun.raise h = some (R5ZRaisedY.book h,bs) ∧
      (∀ e ∈ bs, ∀ x ∈ values (R5ZTreeY.tree e), Tail Y x) ∧
      (∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → yFace.Fin k) ∧
      ∀ g : Heads.Forward, (∃ out, yRun.transfer bRun g (R5ZRaisedY.book h) bs = some out) ↔
        ∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → ∃ y, g k = some y := by
  obtain ⟨_,_,e,_,_,_,k⟩ := R5ZRaiseGridY.charged_result s i
  exact ⟨_,e,liftY_read v e (fun d m => R5ZYFirst.native_iff.mp (k d m).1)⟩

theorem liftY_cases {h : Word} (v : yFace.Fin h)
    (q : (R5ZRaisedY.book h).high = [] ∨ R5ZRaiseGridY.LastPacket h) :
    ∃ bs, yRun.raise h = some (R5ZRaisedY.book h,bs) ∧
      (∀ e ∈ bs, ∀ x ∈ values (R5ZTreeY.tree e), Tail Y x) ∧
      (∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → yFace.Fin k) ∧
      ∀ g : Heads.Forward, (∃ out, yRun.transfer bRun g (R5ZRaisedY.book h) bs = some out) ↔
        ∀ k, yRun.Calls (R5ZRaisedY.book h) bs k → ∃ y, g k = some y := by
  obtain ⟨_,_,_,_,s⟩ := R5ZRaisedY.stage v.1
  exact liftY v s (q.elim (R5ZRaiseGridY.plain_internal s) (R5ZRaiseGridY.terminal_internal s))

/-- 对调用域额外保持原号有限性。 -/
theorem declinesB : bRun.Declines bFace.Fin where
  raise h v t := LiftRun.ordinary.raise h v.1 t
  drop := by
    intro h v t b w e k m
    obtain ⟨ds,r,_,_,u,_⟩ := liftB v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans r))
    exact ⟨u _ m,(LiftRun.ordinary.drop h v.1 t _ _ e k m).2⟩

/-- 只需有限非稳定实头上实际读得的各块内部合法。 -/
theorem declinesY (read : ∀ h, yFace.Fin h → yRun.stable h = false → ∀ bs,
    R5ZRaisedY.promote h = some (R5ZRaisedY.book h,bs) → R5ZTreeY.LettersOK bs) :
    yRun.Declines yFace.Fin where
  raise := by
    intro h v _
    obtain ⟨bs,e,_⟩ := R5ZRaiseGridY.read v.1
    exact ⟨_,bs,e⟩
  drop := by
    intro h v t b w e k m
    obtain ⟨bs,r,_⟩ := R5ZRaiseGridY.read v.1
    change R5ZRaisedY.promote h = _ at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans r))
    have i := read h v t _ e
    exact ⟨(liftY_read v e i).2.1 _ m,(R5ZStableY.descend v.1 t e i m).2⟩

open R5ZTipStruct (Tree Pass forest resolveTrees)

omit [LinearOrder α] [LinearOrder β] in
/-- 在每一个递归到达的稳定分支，把 `width` 循环与 `resolveTrees` 互换。
    与读者、写者、给定结构预算是否成功无关。 -/
theorem heads_eq {H : α → Prop} (c : A.site.c.Correct N) (drop : A.Declines H)
    (tags : ∀ h, H h → A.stable h = true → Tagged A.site.c (A.site.q.support h))
    (a : R5ZTipStruct.Codec α) (b : R5ZTipStruct.Codec β)
    (ha : a.headLeaves = fun h => (A.site.q.support h).filterMap A.site.c.index)
    (read : α → Option (List (Tree α))) (write : List (Tree β) → Option β)
    (f : α → Option β) (n : α → ℕ) {h : α} (v : H h) :
    let p : Pass α β := ⟨A.site.c.changeSmall D.site.c,f⟩
    A.head D (fun x => (A.site.c.width (A.site.q.support x)).bind fun m =>
      (read x).bind fun l => (forest a b p m (n x) l).bind fun r => write r.2) h =
    A.head D (fun x => (read x).bind fun l => (resolveTrees a b p x (n x) l).bind fun r => write r.2) h := by
  intro p
  apply drop.same_terminals _ v
  intro x w i
  rw [width c (tags x w i),Option.bind_some,resolveTrees,ha]

end R5ZTipTails
