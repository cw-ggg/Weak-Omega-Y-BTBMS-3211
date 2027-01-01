import R5ZLiftStableTransferShape

/-! 从实际逐字母转写读出目标树的全部头，包含任意深度的子树。 -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun.StableTransfer
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
  {F : Face α} {G : Face β} {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
  {f : α → Option β} {b : Books α α} {w : List α} {c : Books β β} {v : List β}
  {x : α} {y : β}

theorem row_heads (a : A.site.Source N S F.real) (d : D.site.Source M T G.real)
    (sx : S x) (r : Row A D N M f x y) (j : β) :
    j ∈ heads (D.site.tree y) ↔ ∃ h ∈ heads (A.site.tree x), f h = some j := by
  have h := (Named.Books.translated.mp r.same.paired).1
  have l := Named.covers a.ready (a.good x sx).toInput
  have u := Named.covers d.ready r.same.good.toInput
  have e := mem_image h j
  simp only [l.high,u.high,List.flatMap_singleton] at e
  exact e

variable (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
include a

theorem output (u : P x) (e : f x = some y) : Q y ∧ Linked A D x y := by
  obtain ⟨_,g,q,m⟩ := a.seg.out x u
  rw [Option.some.inj (g.symm.trans e)] at q m
  refine ⟨q,?_⟩
  change (A.site.q.support x).mapM (A.site.c.moveSmall D.site.c) = some (D.site.q.support y)
  rw [a.left.query,a.left.codec,a.right.query,a.right.codec]
  exact m

include p

theorem aligned_rows : Rows A D N M T f w := by
  apply rows a.left.src a.right.src a.left.sup a.right.graft a.empty p.cover
  constructor
  · intro x m y h
    obtain ⟨q,l⟩ := output a (p.prior x m) h
    exact ⟨(a.target y q).1,l⟩
  exact fun x m z n => a.seg.lt x (p.prior x m) z (p.prior z n)

/-- 每个目标字母及其每个头，都可沿本次转写找到实际来源。 -/
theorem origin (e : A.transfer D f b w = some (c,v)) (y : β) (m : y ∈ v) :
    T y ∧ ∃ x ∈ w, A.finite D f x = some y ∧
      ∀ j, j ∈ heads (D.site.tree y) ↔ ∃ h ∈ heads (A.site.tree x), f h = some j := by
  obtain ⟨x,l,g⟩ := (mem_image (transfer_iff.mp e).2.2 y).mp m
  obtain ⟨t,r⟩ := aligned_rows a p x l y g
  exact ⟨t,x,l,g,row_heads a.left.src a.right.src (p.cover.supply x l) r⟩

theorem target_heads (e : A.transfer D f b w = some (c,v)) :
    ∀ y ∈ v, ∀ j ∈ heads (D.site.tree y), Q j := by
  intro y m j n
  obtain ⟨_,x,l,_,h⟩ := origin a p e y m
  obtain ⟨z,k,g⟩ := (h j).mp n
  exact (output a (p.prior z (.inr ⟨x,l,k⟩)) g).1

theorem target_calls (e : A.transfer D f b w = some (c,v)) :
    ∀ j, D.Calls c v j → Q j := by
  rintro j (m|⟨y,l,k⟩)
  · obtain ⟨x,n,h⟩ := (mem_image (transfer_iff.mp e).2.1 j).mp m
    exact (output a (p.prior x (.inl n)) h).1
  exact target_heads a p e y l j k
end R5Z.Cantor.Queries.LiftRun.StableTransfer
