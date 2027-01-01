import R5ZFrontAcrossLand

/-! 空高册与单个自返实头的判别只涉及前层原始调用。 -/
namespace R5ZFrontAcross.Local
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open StableTransfer (node_map empty_child empty_tail real_child root_iff singleton_test nil_iff)
open Named (Books values)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
  {F : Face α} {G : Face β} {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
  {f : α → Option β} {b : Books α α} {w : List α} {c : Books β β} {v : List β}
  {x : α} {y : β}

theorem child_iff (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w)
    (l : x ∈ w) (r : Row A D N M f x y) {h : α} {j : β} {s : Named α α} {t : Named β β}
    (u : A.site.tree x = .node h s (.tail A.site.empty))
    (z : D.site.tree y = .node j t (.tail D.site.empty)) :
    f h = some j ∧ (s = .tail A.site.empty ↔ t = .tail D.site.empty) := by
  have e := r.applied
  rw [u,z] at e
  obtain ⟨i,m,_⟩ := node_map e
  have n := (a.left.src.good x (p.cover.supply x l)).native
  have d := p.cover.tails a.left.src a.left.sup l
  have small : ∀ z ∈ values s ++ [A.site.empty], R5ZTipTails.Tail N z := by
    intro z q
    have mem : z ∈ [A.site.tree x].flatMap values := by rw [List.flatMap_singleton,u]; exact q
    obtain ⟨v,rfl⟩ := n _ mem
    exact ⟨v,rfl,(N.read v) ▸ d _ mem⟩
  refine ⟨i,empty_child m ?_⟩
  intro z q y g
  exact empty_tail a.left.src.ready a.right.src.ready a.empty
    (small _ (List.mem_append_right _ List.mem_cons_self)) (small _ (List.mem_append_left _ q)) g

variable (left : Rules A F N S) (right : Rules D G M T)
  (a : Local A D F G N M S T P Q f) (p : Piece A F N S P b w)
include left right a p

/-- 只要字母任一侧是实头，转写就恰为对该头的调用。 -/
theorem real_letter (l : x ∈ w) (g : A.finite D f x = some y) :
    (F.real x ↔ G.real y) ∧ (F.real x → P x ∧ f x = some y) := by
  have sx := p.cover.supply x l
  obtain ⟨ty,r⟩ := a.rows p x l y g
  obtain ⟨h,s,u⟩ := a.left.src.one x sx
  obtain ⟨j,t,z⟩ := a.right.src.one y ty
  obtain ⟨i,m⟩ := child_iff a p l r u z
  obtain ⟨b,k⟩ := real_child (root_iff (A:=A) (F:=F) left.src
    (fun _ r => (left.single _ r).1) (fun _ r => (left.single _ r).2) x sx) u
  obtain ⟨c,o⟩ := real_child (root_iff (A:=D) (F:=G) right.src
    (fun _ r => (right.single _ r).1) (fun _ r => (right.single _ r).2) y ty) z
  have d := b.trans (m.trans c.symm)
  refine ⟨d,fun v => ⟨p.prior x (.inr ⟨x,l,?_⟩),?_⟩⟩
  · rw [u,k v]; exact List.mem_cons_self
  rw [k v,o (d.mp v)]
  exact i

theorem self (e : A.transfer D f b w = some (c,v)) (stable : A.Preserves D P f) :
    SelfWord A F b w ↔ SelfWord D G c v := by
  obtain ⟨_,h,m⟩ := transfer_iff.mp e
  refine and_congr (nil_iff h) (singleton_test m ?_)
  intro x l y g
  obtain ⟨q,k⟩ := real_letter left right a p l g
  rw [← q]
  exact and_congr_right fun r => by rw [stable x (k r).1 y (k r).2]

end R5ZFrontAcross.Local
