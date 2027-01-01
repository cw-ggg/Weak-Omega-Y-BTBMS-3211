import R5ZFrontBTGateStep

/-! 压紧词只读首根，恢复原下标；真界另由 iffB 处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontBTGate
open BTBMS R5Z.Cantor R5ZFan R5ZSupportBT R5ZRaisedBT R5ZRaiseJointBT
open R5ZZoneBTRun hiding read restore
open R5Z.Cantor.Codec (forests forests_ok)
open R5ZTreeBT (head book tree)
open R5ZHeadWF (bFace)
open R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (restore Fresh Root)
variable {H k f d x y : Forest} {n : ℕ} {ds : List Forest}

def read (n : ℕ) (f : Forest) : Option (Option Forest) := do
  let w ← word f
  match first w with
  | none => return none
  | some z => return some (← bFace.rename (restore bFace (book f) (n+·)) z)

theorem fin (a : RealHead f) (p : supportLeaves f ⊆ old n) : bFace.Fin f := by
  refine ⟨a,?_⟩
  intro z m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (p m)
  exact ⟨i,rfl⟩

theorem actual (g : encode f = some ds) : word f = some ds ∧ bRun.raise f = some (book f,ds) := by
  obtain ⟨_,w,e,_,rfl⟩ := encode_iff.mp g
  have t : word f = some (scanLetters w) := by rw [word,e,Option.map_some]
  exact ⟨t,by change (word f).map (fun w => (book f,w)) = _;rw [t];rfl⟩

theorem fresh (p : supportLeaves f ⊆ old n) (u : supportLeaves k ⊆ old n) (a : RealHead f) :
    Fresh bFace ((book f).old ++ supportLeaves k) (n+·) := by
  refine ⟨fun _ _ l => Nat.add_lt_add_left l _,?_⟩
  intro i m
  have z := (List.mem_append.mp m).elim (fun h => p (old_sub a h)) (fun h => u h)
  obtain ⟨_,l,e⟩ := R5ZRaiseImageBT.label_mem.mp z
  exact (forests_ok.tag_inj e) ▸ l

theorem agree (a : RealHead f) (p : supportLeaves f ⊆ old n) {i : ℕ}
    (l : i < (book f).old.length + (book f).high.length) :
    reprice bFace (book f) (table n f) (bFace.c.tag i) =
      restore bFace (book f) (n+·) (bFace.c.tag i) := by
  have t := R5ZRaiseTagsBT.old (fin a p)
  by_cases h : i < (book f).old.length
  · have k := List.getElem?_eq_getElem h
    obtain ⟨j,e⟩ := t _ (List.getElem_mem h)
    rw [R5ZFrontBound.low rulesB.model t k,e]
    rw [e] at k
    exact low_slot a p k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have m : j < (book f).high.length := by omega
  rw [R5ZFrontBound.high rulesB.model]
  exact high_slot a p (List.getElem?_eq_getElem m)

theorem restore_first (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (g : encode f = some (d::ds))
    (e : bFace.rename (reprice bFace (book f) (table n f)) d = some x) :
    bFace.rename (restore bFace (book f) (n+·)) (head d) = some (head x) := by
  have v := rulesB.cover _ a _ _ (actual g).2
  have m : d ∈ d::ds := .head _
  have j := v.supply _ m
  have z := padded a p
  have onD := R5ZLiftAcrossOrder.labels rulesB.toSide v m z.dst.old.order z.dst.high z.old z.high
  obtain ⟨x₁,q,b,r⟩ := R5ZLiftJointBT.renameTree.run _ j _ onD
  obtain rfl := Option.some.inj (q.symm.trans e)
  change Named.mapAt _ _ _ (tree d) = some (tree x₁) at r
  rw [R5ZTreeBT.tree_eq j.1,R5ZTreeBT.tree_eq b.1] at r
  obtain ⟨_,_,_,k,u⟩ := R5ZFrontBound.node r
  rw [←(Named.node.inj u).1] at k
  have hd : head d ∈ Named.heads (tree d) := by rw [R5ZTreeBT.tree_eq j.1];exact .head _
  have s := rulesB.sup.head j hd
  have t := rulesB.src.real _ j _ hd
  have onId : Queries.On B B some (supportLeaves (head d)) := by
    refine ⟨fun y l => ⟨(onD.values _ (s l)).1,_,rfl,(onD.values _ (s l)).1⟩,?_⟩
    intro _ _ _ _ lt _ _ e₁ e₂
    obtain rfl := Option.some.inj e₁
    obtain rfl := Option.some.inj e₂
    exact lt
  refine rulesB.model.law.compose _ t _ onId _ (rulesB.model.law.identity _ t some (fun _ _ => rfl))
    _ (onD.sub s) _ k _ ?_
  intro y l
  obtain ⟨i,h,rfl⟩ := (v.full y).mp (List.mem_flatMap.mpr ⟨_,m,s l⟩)
  exact agree a p h

theorem read_eq (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (g : encode f = some ds) (r : Readback (book f) (table n f) ds y) :
    read n f = some (first (scanLetters y)) := by
  have q := Table.map_iff.mp r.mapped
  generalize scanLetters y = vs at q ⊢
  rw [read,(actual g).1]
  cases q with
  | nil => rfl
  | cons h _ =>
    have k := restore_first a p g h
    simp only [Option.bind_eq_bind,Option.bind_some,first,List.head?_cons,Option.map_some,k]
    rfl

theorem true_test (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (b : bRun.Level bFace 0 k) (u : supportLeaves k ⊆ old n)
    (e : read n f = some (first ds)) : f < k ↔ ∀ z ∈ first ds, z < k := by
  obtain ⟨w,g⟩ := R5ZRaiseNativeBT.domain.mpr a
  have j := level_zero.mp b
  rw [R5ZFrontBound.iffB (fin a p) j.1 j.2 (actual g).2 (fresh p u a)]
  rw [read,(actual g).1] at e
  cases w with
  | nil =>
    have l : first ds = none := Option.some.inj e.symm
    simp [Root,R5ZTipDepth.top,l]
  | cons d w =>
    have t := (rulesB.cover _ a _ _ (actual g).2).supply d List.mem_cons_self
    have q : bRun.site.tree d = _ := R5ZTreeBT.tree_eq t.1
    rw [Root,R5ZTipDepth.top,q,List.forall_mem_singleton]
    generalize first ds = v at e ⊢
    simp only [first,List.head?_cons,Option.map_some,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
    obtain ⟨z,h,rfl⟩ := e
    simp [h]

theorem first_info (a : RealHead f) (r : Raised (table n f) f y)
    (l : R5ZStableBT.stable f = false) (m : x ∈ first (scanLetters y)) :
    RealHead x ∧ R5ZStableBT.budget x < R5ZStableBT.budget f ∧
      supportLeaves x ⊆ old (n+(book f).high.length) := by
  obtain ⟨d,j,rfl⟩ := Option.map_eq_some_iff.mp m
  have t := List.mem_of_mem_head? j
  have i := R5ZRaiseTagsBT.supplied r a t
  have h : head d ∈ Named.heads (tree d) := by rw [R5ZTreeBT.tree_eq i.1];exact .head _
  obtain ⟨v,b⟩ := R5ZRaiseDescBT.upperRank r a (R5ZRaiseNativeBT.interior r a)
    (fun s => Bool.false_ne_true (l.symm.trans (R5ZStableBT.stable_iff.mpr s))) t h
  rw [R5ZStableBT.budget_eq,R5ZStableBT.budget_eq]
  refine ⟨v,b,?_⟩
  intro z w
  have k := R5ZRaiseTagsBT.letter r a t ((R5ZTreeSB.support_iff i).mpr (.inr ⟨_,h,w⟩))
  obtain ⟨u,rfl⟩ := R5ZRaiseTagsBT.directory r z k
  obtain ⟨v,m,g⟩ := R5ZTreeSB.mem_directory.mp k
  obtain ⟨_,_,c,_⟩ := Table.memberRight (R5ZRaiseTagsBT.scans r).2 m
  refine R5ZRaiseImageBT.label_mem.mpr ⟨u,?_,rfl⟩
  rcases (R5ZRaiseTagsBT.price_iff r.order c u).mp g with ⟨_,_,_,_,e⟩|⟨_,⟨_,_,e⟩,rfl⟩
  · have q := (List.getElem?_eq_some_iff.mp e).1
    simp only [table,old,R5ZRaiseImageBT.labels,List.length_map,List.length_range] at q
    exact q.trans_le (Nat.le_add_right _ _)
  simp only [table,old,R5ZRaiseImageBT.labels,List.length_map,List.length_range]
  exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp e).1 _

theorem read_ge (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (l : R5ZStableBT.stable f = false) (s : Shape H) (u : supportLeaves H ⊆ old n) (h : H ≤ f) :
    ∃ x, read n f = some (some x) ∧ H ≤ x ∧ RealHead x ∧
      R5ZStableBT.budget x < R5ZStableBT.budget f ∧ supportLeaves x ⊆ old (n+(book f).high.length) := by
  obtain ⟨_,g⟩ := R5ZRaiseNativeBT.domain.mpr a
  obtain ⟨_,r,w⟩ := mount_more g (padded a p)
  obtain ⟨⟨v,rfl⟩,k,_⟩ := R5ZRaiseNativeBT.native r a
  obtain ⟨x,e,b⟩ := first_ge s k (le_of_not_gt (mt (compare r s u).mpr h.not_gt))
  exact ⟨_,(read_eq a p g w).trans (congrArg some e),b,first_info a r l e⟩
end R5ZFrontBTGate
