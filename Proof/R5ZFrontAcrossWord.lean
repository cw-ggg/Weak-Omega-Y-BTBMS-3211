import R5ZFrontAcrossLocal

/-! 只对实际字母树出现的头检查换名后的域资格。 -/
namespace R5ZFrontAcross.Local
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Named (Books heads SmallTails values)
open R5ZLiftAcrossOrder (merge slot_total slot_same labels tree_square tail_square)
open R5ZFrontBound (Occurs)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b c B : Books α α} {e a E : Books β β} {w v : List α} {u t : List β}

theorem union_map (h : Local A D F G N M S T P Q f)
    (l : Piece A F N S P b w) (r : Piece A F N S P c v)
    (i : A.transfer D f b w = some (e,u)) (j : A.transfer D f c v = some (a,t)) :
    (unionBook b c).old.mapM (F.c.moveSmall G.c) = some (unionBook e a).old ∧
    (unionBook b c).high.mapM f = some (unionBook e a).high := by
  obtain ⟨o,p,_⟩ := transfer_iff.mp i
  obtain ⟨s,q,_⟩ := transfer_iff.mp j
  rw [h.left.codec,h.right.codec] at o s
  refine ⟨merge o s ?_,merge p q ?_⟩
  · have tags : Tagged F.c (b.old ++ c.old) := List.forall_mem_append.mpr ⟨l.low,r.low⟩
    intro x m y n z d g k w'
    obtain ⟨_,rfl⟩ := tags x m
    obtain ⟨_,rfl⟩ := tags y n
    rw [h.left.model.ready.toCorrect.move_tag] at k w'
    rw [← Option.some.inj k,← Option.some.inj w']
    exact h.right.model.ready.tag_order (h.left.model.ready.tag_order.lt_iff_lt.mp z)
  have prior : ∀ x ∈ b.high ++ c.high, P x := List.forall_mem_append.mpr
    ⟨fun _ m => l.prior _ (.inl m),fun _ m => r.prior _ (.inl m)⟩
  exact fun x m y n => h.seg.lt x (prior _ m) y (prior _ n)

theorem commute (h : Local A D F G N M S T P Q f)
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

variable {x : α} {y : β} {k : α → Option α} {l : β → Option β} {w' : List α}

theorem letter (h : Local A D F G N M S T P Q f)
    (left : RenameTree A F N S) (right : RenameTree D G M T)
    (s : S x) (t : T y) (row : Row A D N M f x y)
    (prior : ∀ i ∈ heads (A.site.tree x), P i)
    (actual : ∀ i ∈ heads (A.site.tree x), ∀ z, F.rename k i = some z → P z)
    (low : Tagged A.site.c (A.site.q.support x))
    (a : On N N k (A.site.q.support x)) (d : On M M l (D.site.q.support y))
    (tag : ∀ i j, k i = some j → ∃ n, j = A.site.c.tag n)
    (comm : ∀ i ∈ A.site.q.support x,
      (k i).bind (A.site.c.moveSmall D.site.c) = (A.site.c.moveSmall D.site.c i).bind l) :
    ∃ z r, F.rename k x = some z ∧ G.rename l y = some r ∧ A.finite D f z = some r ∧
      S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z] := by
  obtain ⟨z,u,g,b'⟩ := left.run x s k a
  obtain ⟨r,v,j,c'⟩ := right.run y t l d
  have sq := tree_square (P:=P) (V:=fun z => N.score z < Small.limit) b' row.applied c'
  have hi : ∀ i ∈ heads (A.site.tree x), ∀ o ∈ heads (D.site.tree y), ∀ z r,
      F.rename k i = some z → f i = some o → G.rename l o = some r → P z ∧ f z = some r := by
    intro i m o n z' r'
    have sub := h.left.sup.head s m
    intro e f' g
    have p := actual _ m _ e
    exact ⟨p,(h.renamed (prior i m) p (a.sub sub) (d.sub (h.right.sup.head t n))
      (fun _ b => comm _ (sub b)) e f' g).1⟩
  have lo : ∀ i ∈ values (A.site.tree x), ∀ o ∈ values (D.site.tree y), ∀ z r,
      A.site.c.rename k i = some z → A.site.c.changeSmall D.site.c i = some o →
      D.site.c.rename l o = some r → N.score z < Small.limit ∧ A.site.c.changeSmall D.site.c z = some r := by
    intro i m o n z' r'
    have sub : leaves (A.site.c.read i).term ⊆ A.site.q.support x := fun _ e =>
      h.left.sup.low s (Table.inside.mpr ⟨_,List.mem_map_of_mem m,e⟩)
    have sub' : leaves (D.site.c.read o).term ⊆ D.site.q.support y := fun _ e =>
      h.right.sup.low t (Table.inside.mpr ⟨_,List.mem_map_of_mem n,e⟩)
    exact tail_square h.left.src.ready.toCorrect h.right.src.ready.toCorrect
      ((h.left.src.good _ s).native _ (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,m⟩))
      (fun _ e => low _ (sub e)) (a.sub sub) (d.sub sub') tag (fun _ e => comm _ (sub e))
  obtain ⟨i,lz,eq,p,q⟩ := sq hi lo
  have le := h.left.src.height_le g
  have bound := eq.le.trans le
  refine ⟨z,r,u,v,?_,g,p,by simpa only [SmallTails,List.flatMap_singleton] using q⟩
  rw [finite,fixed_map le lz,i,Option.map_some,h.right.src.recover _ j _ bound]

theorem word (h : Local A D F G N M S T P Q f)
    (left : RenameTree A F N S) (right : RenameTree D G M T)
    (v : Piece A F N S P b w) (d : A.transfer D f b w = some (e,u))
    (old : B.old.mapM (F.c.moveSmall G.c) = some E.old) (high : B.high.mapM f = some E.high)
    (r : B.old.Pairwise (· < ·)) (s : B.high.Pairwise (· < ·))
    (r' : E.old.Pairwise (· < ·)) (s' : E.high.Pairwise (· < ·))
    (o : b.old ⊆ B.old) (p : b.high ⊆ B.high) (o' : e.old ⊆ E.old) (p' : e.high ⊆ E.high)
    (actual : ∀ i, Occurs A w i → ∀ z, F.rename (reprice F b B) i = some z → P z)
    (run : w.mapM (F.rename (reprice F b B)) = some w') :
    (∃ t, u.mapM (G.rename (reprice G e E)) = some t ∧ w'.mapM (A.finite D f) = some t) ∧
    ∀ z ∈ w', S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z] := by
  have a := h.rows v
  have target := h.cover v d
  have tr := (transfer_iff.mp d).2.2
  have each : ∀ x ∈ w, ∀ y ∈ u, A.finite D f x = some y →
      ∃ z t, F.rename (reprice F b B) x = some z ∧ G.rename (reprice G e E) y = some t ∧
      A.finite D f z = some t ∧ S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧
      SmallTails N [A.site.tree z] := by
    intro x m y n i
    obtain ⟨j,g⟩ := a _ m _ i
    have full := fun z (t : z ∈ A.site.q.support x) =>
      (v.cover.full z).mp (List.mem_flatMap.mpr ⟨_,m,t⟩)
    refine letter h left right (v.cover.supply x m) j g (fun _ t => v.prior _ (.inr ⟨_,m,t⟩))
      (fun _ t => actual _ ⟨_,m,t⟩) ?_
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

/-- 即使新词没有原头，重标后所有目标头也已经在对应域中。 -/
theorem target_word (h : Local A D F G N M S T P Q f)
    (p : ∀ z ∈ w, S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z])
    (d : w.mapM (A.finite D f) = some u) : ∀ i, Occurs D u i → Q i := by
  rintro i ⟨y,m,n⟩
  obtain ⟨x,l,e⟩ := Table.memberRight (Table.map_iff.mp d) m
  obtain ⟨s,r,t⟩ := p _ l
  exact h.target_heads s r (h.supplied s r t e).2 _ n

end R5ZFrontAcross.Local
