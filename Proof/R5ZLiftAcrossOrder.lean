import R5ZLiftAcrossOrderLetter
/-! 非稳定实头的两次独立传送在共同册中保持严格序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftAcrossOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Named (Books heads SmallTails)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b B : Books α α} {e E : Books β β} {w w' : List α} {u : List β}

theorem labels (s : Side A F N S) (v : A.Cover N S F.real b w) {x : α} (m : x ∈ w)
    (r : B.old.Pairwise (· < ·)) (t : B.high.Pairwise (· < ·))
    (o : b.old ⊆ B.old) (p : b.high ⊆ B.high) :
    On N N (reprice F b B) (A.site.q.support x) := by
  apply reprice_on s.model v.old.order v.high r t o p
  intro z j
  rw [← s.codec]
  exact (v.full _).mp (List.mem_flatMap.mpr ⟨_,m,j⟩)

theorem commute (h : Align A D F G N M S T P Q f)
    (d : A.transfer D f b w = some (e,u))
    (old : B.old.mapM (F.c.moveSmall G.c) = some E.old) (high : B.high.mapM f = some E.high)
    (r : B.old.Pairwise (· < ·)) (s : B.high.Pairwise (· < ·))
    (r' : E.old.Pairwise (· < ·)) (s' : E.high.Pairwise (· < ·))
    (o : b.old ⊆ B.old) (p : b.high ⊆ B.high) {z : α}
    (m : ∃ i < b.old.length + b.high.length, z = A.site.c.tag i) :
    (reprice F b B z).bind (A.site.c.moveSmall D.site.c) =
      (A.site.c.moveSmall D.site.c z).bind (reprice G e E) := by
  obtain ⟨i,k,rfl⟩ := m
  obtain ⟨a,c,_⟩ := transfer_iff.mp d
  rw [h.left.codec,h.right.codec] at a ⊢
  obtain ⟨j,t⟩ := slot_total o p k
  have t' := slot_same a c old high r s r' s' t
  unfold reprice
  rw [h.left.model.ready.toCorrect.move_tag,Option.bind_some,
    h.left.model.ready.index,h.right.model.ready.index,Option.bind_some,Option.bind_some,
    t,t',Option.map_some,Option.bind_some,h.left.model.ready.toCorrect.move_tag,Option.map_some]

theorem word (h : Align A D F G N M S T P Q f)
    (left : RenameTree A F N S) (right : RenameTree D G M T)
    (v : Piece A F N S P b w) (d : A.transfer D f b w = some (e,u))
    (old : B.old.mapM (F.c.moveSmall G.c) = some E.old) (high : B.high.mapM f = some E.high)
    (r : B.old.Pairwise (· < ·)) (s : B.high.Pairwise (· < ·))
    (r' : E.old.Pairwise (· < ·)) (s' : E.high.Pairwise (· < ·))
    (o : b.old ⊆ B.old) (p : b.high ⊆ B.high) (o' : e.old ⊆ E.old) (p' : e.high ⊆ E.high)
    (run : w.mapM (F.rename (reprice F b B)) = some w') :
    (∃ t, u.mapM (G.rename (reprice G e E)) = some t ∧ w'.mapM (A.finite D f) = some t) ∧
    ∀ z ∈ w', S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z] := by
  have k := checks h v
  have a := rows h.left.src h.right.src h.left.sup h.right.graft h.empty v.cover k
  have l : Tagged A.site.c b.old := h.left.codec.symm ▸ v.low
  have target := a.cover h.left.src h.right.src h.left.sup h.right.sup v.cover l k d
  have tr := (transfer_iff.mp d).2.2
  have each : ∀ x ∈ w, ∀ y ∈ u, A.finite D f x = some y →
      ∃ z t, F.rename (reprice F b B) x = some z ∧ G.rename (reprice G e E) y = some t ∧
      A.finite D f z = some t ∧ S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧
      SmallTails N [A.site.tree z] := by
    intro x m y n i
    obtain ⟨j,g⟩ := a _ m _ i
    have full := fun z (t : z ∈ A.site.q.support x) =>
      (v.cover.full z).mp (List.mem_flatMap.mpr ⟨_,m,t⟩)
    refine letter h left right (v.cover.supply x m) j g (fun _ t => v.prior _ (.inr ⟨_,m,t⟩)) ?_
      (labels h.left v.cover m r s o p) (labels h.right target n r' s' o' p') ?_
      (fun _ t => commute h d old high r s r' s' o p (full _ t))
    · intro z t
      obtain ⟨_,_,e'⟩ := full z t
      exact ⟨_,e'⟩
    intro z t eq
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [h.left.codec]
    exact ⟨_,rfl⟩
  constructor
  · obtain ⟨t,j⟩ := (Table.map_all (xs:=u) (f:=G.rename (reprice G e E))).mpr (by
      intro y n
      obtain ⟨x,m,i⟩ := Table.memberRight (Table.map_iff.mp tr) n
      obtain ⟨_,_,_,e',_⟩ := each x m y n i
      exact ⟨_,e'⟩)
    refine ⟨_,j,?_⟩
    have eq : (w.mapM (F.rename (reprice F b B))).bind (List.mapM (A.finite D f)) =
        (w.mapM (A.finite D f)).bind (List.mapM (G.rename (reprice G e E))) := by
      rw [Table.map_bind,Table.map_bind]
      apply Table.map_same
      intro x m
      obtain ⟨y,n,i⟩ := Table.memberLeft (Table.map_iff.mp tr) m
      obtain ⟨_,_,a',b',c',_⟩ := each x m y n i
      rw [a',i,Option.bind_some,Option.bind_some,b',c']
    rwa [run,tr,Option.bind_some,Option.bind_some,j] at eq
  intro z m
  obtain ⟨x,n,i⟩ := Table.memberRight (Table.map_iff.mp run) m
  obtain ⟨y,k',e'⟩ := Table.memberLeft (Table.map_iff.mp tr) n
  obtain ⟨z',_,o'',_,_,q⟩ := each x n y k' e'
  exact Option.some.inj (o''.symm.trans i) ▸ q

theorem included (xs ys : List α) :
    xs ⊆ ((xs ++ ys).insertionSort (· ≤ ·)).dedup ∧
    ys ⊆ ((xs ++ ys).insertionSort (· ≤ ·)).dedup := by
  constructor <;> intro x m <;> simp [m]

/-- 只用两侧重标树及已有对齐条件，无需为任一目标词指定原头。 -/
theorem across (h : Align A D F G N M S T P Q f)
    (left : RenameTree A F N S) (right : RenameTree D G M T) : AcrossLT A D F G N S P f := by
  intro b w c v l r e u a t i j lt
  obtain ⟨old,high⟩ := union_map h l r i j
  obtain ⟨x,y,k,m,q⟩ := lt
  obtain ⟨⟨x',g,p⟩,s⟩ := word h left right l i old high (ordered _) (ordered _) (ordered _) (ordered _)
    (included _ _).1 (included _ _).1 (included _ _).1 (included _ _).1 k
  obtain ⟨⟨y',o,d⟩,z⟩ := word h left right r j old high (ordered _) (ordered _) (ordered _) (ordered _)
    (included _ _).2 (included _ _).2 (included _ _).2 (included _ _).2 m
  exact ⟨x',y',g,o,strict_list q p d (fun _ a' _ b' u' _ _ => finite_lt h (s _ a') (z _ b') u')⟩

end R5ZLiftAcrossOrder
