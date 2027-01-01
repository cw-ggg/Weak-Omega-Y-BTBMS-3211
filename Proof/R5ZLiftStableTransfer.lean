import R5ZLiftStableTransferHeads

/-! 实际转写保持并反映空高册与单个稳定实头的合取。 -/
set_option autoImplicit false
namespace R5Z.Cantor.Queries.LiftRun.StableTransfer
open Named (Books heads values)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
section General
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
  {F : Face α} {G : Face β} {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
  {f : α → Option β} {b : Books α α} {w : List α} {c : Books β β} {v : List β}
  {x : α} {y : β}

theorem child_iff (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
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

omit [LinearOrder α] in
theorem real_child (root : ∀ h, A.site.tree x = .node h (.tail A.site.empty) (.tail A.site.empty)
    ↔ x = h ∧ F.real x) {h : α} {s : Named α α}
    (e : A.site.tree x = .node h s (.tail A.site.empty)) :
    (F.real x ↔ s = .tail A.site.empty) ∧ (F.real x → x = h) := by
  have k (r : F.real x) := Named.node.inj (e.symm.trans ((root x).mpr ⟨rfl,r⟩))
  refine ⟨⟨fun r => (k r).2.1,?_⟩,fun r => (k r).1.symm⟩
  rintro rfl
  exact ((root h).mp e).2

variable (left : ∀ x, S x → ∀ h,
    A.site.tree x = .node h (.tail A.site.empty) (.tail A.site.empty) ↔ x = h ∧ F.real x)
  (right : ∀ y, T y → ∀ j,
    D.site.tree y = .node j (.tail D.site.empty) (.tail D.site.empty) ↔ y = j ∧ G.real y)
  (a : Align A D F G N M S T P Q f) (p : Piece A F N S P b w)
include left right a p

/-- 只要字母任一侧是实头，转写就恰为对该头的调用。 -/
theorem real_letter (l : x ∈ w) (g : A.finite D f x = some y) :
    (F.real x ↔ G.real y) ∧ (F.real x → P x ∧ f x = some y) := by
  have sx := p.cover.supply x l
  obtain ⟨ty,r⟩ := aligned_rows a p x l y g
  obtain ⟨h,s,u⟩ := a.left.src.one x sx
  obtain ⟨j,t,z⟩ := a.right.src.one y ty
  obtain ⟨i,m⟩ := child_iff a p l r u z
  obtain ⟨b,k⟩ := real_child (left x sx) u
  obtain ⟨c,o⟩ := real_child (right y ty) z
  have d := b.trans (m.trans c.symm)
  refine ⟨d,fun v => ⟨p.prior x (.inr ⟨x,l,?_⟩),?_⟩⟩
  · rw [u,k v]; exact List.mem_cons_self
  rw [k v,o (d.mp v)]
  exact i

theorem transfer_iff_stable (e : A.transfer D f b w = some (c,v))
    (stable : ∀ x, P x → ∀ y, f x = some y → A.stable x = D.stable y) :
    (b.high = [] ∧ ∃ x, w = [x] ∧ F.real x ∧ A.stable x = true) ↔
    (c.high = [] ∧ ∃ y, v = [y] ∧ G.real y ∧ D.stable y = true) := by
  obtain ⟨_,h,m⟩ := transfer_iff.mp e
  refine and_congr (nil_iff h) (singleton_test m ?_)
  intro x l y g
  obtain ⟨q,k⟩ := real_letter left right a p l g
  rw [← q]
  exact and_congr_right fun r => by rw [stable x (k r).1 y (k r).2]

end General
section WeakToOrdinary
variable {P : Word → Prop} {Q : Forest → Prop} {f : Word → Option Forest}
  {b : Books Word Word} {w : List Word} {c : Books Forest Forest} {v : List Forest}
  (a : Align yRun bRun yFace bFace Y B R5ZYFirst.Native R5ZSupportBT.Supplied P Q f)
  (p : Piece yRun yFace Y R5ZYFirst.Native P b w) (e : yRun.transfer bRun f b w = some (c,v))
include a p e

theorem headsY : ∀ y ∈ v, ∀ j ∈ heads (bRun.site.tree y), Q j := target_heads a p e

theorem stableY (stable : ∀ x, P x → ∀ y, f x = some y → yRun.stable x = bRun.stable y) :
    (b.high = [] ∧ ∃ x, w = [x] ∧ yFace.real x ∧ yRun.stable x = true) ↔
    (c.high = [] ∧ ∃ y, v = [y] ∧ bFace.real y ∧ bRun.stable y = true) :=
  transfer_iff_stable rootY rootB a p e stable
end WeakToOrdinary

section OrdinaryToWeak
variable {P : Forest → Prop} {Q : Word → Prop} {f : Forest → Option Word}
  {b : Books Forest Forest} {w : List Forest} {c : Books Word Word} {v : List Word}
  (a : Align bRun yRun bFace yFace B Y R5ZSupportBT.Supplied R5ZYFirst.Native P Q f)
  (p : Piece bRun bFace B R5ZSupportBT.Supplied P b w) (e : bRun.transfer yRun f b w = some (c,v))
include a p e

theorem headsB : ∀ y ∈ v, ∀ j ∈ heads (yRun.site.tree y), Q j := target_heads a p e

theorem stableB (stable : ∀ x, P x → ∀ y, f x = some y → bRun.stable x = yRun.stable y) :
    (b.high = [] ∧ ∃ x, w = [x] ∧ bFace.real x ∧ bRun.stable x = true) ↔
    (c.high = [] ∧ ∃ y, v = [y] ∧ yFace.real y ∧ yRun.stable y = true) :=
  transfer_iff_stable rootB rootY a p e stable
end OrdinaryToWeak
end R5Z.Cantor.Queries.LiftRun.StableTransfer
