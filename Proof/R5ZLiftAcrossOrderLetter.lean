import R5ZLiftAcrossOrderTree
/-! 重标后的实头仍在原段。比较来自不同词的字母时只合并实际调用。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftAcrossOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Named (Books heads values height mapAt SmallTails)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b : Books α α} {w : List α} {x z : α} {y r : β} {k : α → Option α} {l : β → Option β}

theorem checks (h : Align A D F G N M S T P Q f) (p : Piece A F N S P b w) :
    A.Checks D G.real f b w := by
  refine ⟨?_,fun _ i _ j => h.seg.lt _ (p.prior _ i) _ (p.prior _ j)⟩
  intro d m y' e
  obtain ⟨v,g,j,a⟩ := h.seg.out _ (p.prior _ m)
  obtain rfl := Option.some.inj (g.symm.trans e)
  refine ⟨(h.target v j).1,?_⟩
  unfold Linked
  rwa [h.left.query,h.left.codec,h.right.query,h.right.codec]

theorem head_square (h : Align A D F G N M S T P Q f) (p : P x)
    (a : On N N k (A.site.q.support x)) (d : On M M l (D.site.q.support y))
    (tag : ∀ i j, k i = some j → ∃ n, j = A.site.c.tag n)
    (comm : ∀ i ∈ A.site.q.support x,
      (k i).bind (A.site.c.moveSmall D.site.c) = (A.site.c.moveSmall D.site.c i).bind l)
    (i : F.rename k x = some z) (j : f x = some y) (o : G.rename l y = some r) :
    P z ∧ f z = some r := by
  rw [h.left.query] at a
  rw [h.right.query] at d
  rw [h.left.codec] at tag
  rw [h.left.query,h.left.codec,h.right.codec] at comm
  obtain ⟨v,m⟩ := h.left.model.law.forward (h.fin x p).1 a i
  have q : P z := by
    apply h.inv _ p _ a _ i
    refine ⟨v,?_⟩
    intro u t
    obtain ⟨_,_,g⟩ := Table.memberRight (Table.map_iff.mp m) t
    exact tag _ _ g
  exact ⟨q,(h.nat.rename _ p _ j _ _ a d comm _ i q).trans o⟩

theorem letter (h : Align A D F G N M S T P Q f)
    (left : RenameTree A F N S) (right : RenameTree D G M T)
    (s : S x) (t : T y) (row : Row A D N M f x y)
    (prior : ∀ i ∈ heads (A.site.tree x), P i) (low : Tagged A.site.c (A.site.q.support x))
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
    exact head_square h (prior i m) (a.sub sub) (d.sub (h.right.sup.head t n)) tag
      (fun _ b => comm _ (sub b))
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

theorem supplied (h : Align A D F G N M S T P Q f) (s : S x)
    (p : ∀ i ∈ heads (A.site.tree x), P i) (l' : SmallTails N [A.site.tree x])
    (e : A.finite D f x = some y) : T y ∧ Row A D N M f x y := by
  refine graft h.left.src h.right.src h.right.graft h.empty s l'
    (fun _ i _ j => h.seg.lt _ (p _ i) _ (p _ j)) ?_ e
  intro i m t g
  obtain ⟨v,d,q,_⟩ := h.seg.out i (p _ m)
  obtain rfl := Option.some.inj (d.symm.trans g)
  exact (h.target v q).1

/-- 与 `Rows.rising` 同用 `Row.lt`，两枚字母不必同属一张满覆盖表。 -/
theorem finite_lt (h : Align A D F G N M S T P Q f)
    (p : S x ∧ (∀ i ∈ heads (A.site.tree x), P i) ∧ SmallTails N [A.site.tree x])
    (q : S z ∧ (∀ i ∈ heads (A.site.tree z), P i) ∧ SmallTails N [A.site.tree z])
    (m : x < z) (e : A.finite D f x = some y) (d : A.finite D f z = some r) : y < r := by
  obtain ⟨s,a⟩ := supplied h p.1 p.2.1 p.2.2 e
  obtain ⟨t,b'⟩ := supplied h q.1 q.2.1 q.2.2 d
  have u : ∀ i ∈ heads (A.site.tree x) ++ heads (A.site.tree z), P i :=
    List.forall_mem_append.mpr ⟨p.2.1,q.2.1⟩
  exact a.lt h.left.src h.right.src p.1 q.1 s t p.2.2 q.2.2 b'
    (fun _ i _ j => h.seg.lt _ (u _ i) _ (u _ j)) m

end R5ZLiftAcrossOrder
