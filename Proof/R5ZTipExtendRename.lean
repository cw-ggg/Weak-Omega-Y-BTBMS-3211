import R5ZTipExtendLayer

namespace R5ZTipExtend
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZTipStruct (Tip Packet)
open R5ZTipOrder
open R5ZHeadWF (yFace bFace)
variable {X Z : Type} {π : ℕ → ℕ} {C : Codec X} {N : Names X} {D : Codec Z} {J : Names Z}
  {xs : List X}

theorem on_tags (c : C.Correct N) (h : Tagged C xs) (s : StrictMono π) :
    On N N (relabel C π) xs := by
  constructor
  · intro x i
    obtain ⟨j,rfl⟩ := h _ i
    exact ⟨by rw [Fixed,c.tag,Small.epsilon],_,tag c _ _,by rw [Fixed,c.tag,Small.epsilon]⟩
  intro x i y j l a b u v
  obtain ⟨p,rfl⟩ := h _ i
  obtain ⟨q,rfl⟩ := h _ j
  rw [tag c] at u v
  rw [← Option.some.inj u,← Option.some.inj v,c.tag,c.tag,Small.increase.lt_iff_lt,s.lt_iff_lt]
  rwa [c.tag,c.tag,Small.increase.lt_iff_lt] at l

theorem square (c : C.Correct N) (d : D.Correct J) (h : Tagged C xs) (π : ℕ → ℕ) :
    ∀ x ∈ xs, (relabel C π x).bind (C.moveSmall D) = (C.moveSmall D x).bind (relabel D π) := by
  intro x i
  obtain ⟨p,rfl⟩ := h _ i
  rw [tag c,c.move_tag,Option.bind_some,Option.bind_some,c.move_tag,tag d]

variable [LinearOrder X] [SizeOf X] {A : Book X} {F : Face X} {x h u : X}
  {w : List (Packet X)} {as l : List (Tip X)} {m M : ℕ}

/-- 读写、原生值和字典接口。两侧均在下面直接实例化。 -/
structure Frames (A : Book X) (F : Face X) : Prop where
  model : F.Model A.N
  codec : A.C = F.c
  support : ∀ x, A.C.directory (A.side.F.values x) = F.q.support x
  valid : ∀ x, F.real x → A.side.valid x
  native : ∀ x, F.real x → Codec.Native A.N (A.side.F.values x)
  live : ∀ x, F.real x → A.zero ∉ A.side.F.values x
  back : ∀ x, F.real x → A.side.F.install (A.side.F.body x) (A.side.F.values x) = some x
  run : ∀ x, A.side.valid x → ∀ k ys,
    (A.side.F.values x).mapM (A.C.rename k) = some ys →
    F.rename k x = A.side.F.install (A.side.F.body x) ys

set_option maxHeartbeats 1600000
open R5ZZoneYRun R5Z.Letter in
theorem weak_frames (l : List (Tip (List ℕ))) (d : All (Valid R5ZTipOrder.Y.weak).tip l) (n : ℕ) :
    Frames (weak l d n) yFace where
  model := Heads.weak_model
  codec := rfl
  support _ := rfl
  valid _ h := actual h.1 false
  native _ h := native_names h.1
  live _ h i := (R5ZTipOrder.Y.ready (actual h.1 false) _ i).2 rfl
  back x h := by
    change R5ZTipCompress.YSide.frame.install (R5ZTipCompress.YSide.frame.body x) (names x) = _
    rw [R5ZTipOrder.Y.install (actual h.1 false) rfl]
    change some (dropBase (render (refill (atHead false x) (values (atHead false x))))) = _
    rw [refill_same]
    obtain ⟨g,r,_,t⟩ := actual h.1 false
    rw [r];exact congrArg some t.symm
  run x h k ys e := by
    change (names x).mapM (Codec.words.rename k) = some ys at e
    change R5ZZoneYRun.rename k x = R5ZTipCompress.YSide.frame.install (R5ZTipCompress.YSide.frame.body x) ys
    rw [R5ZZoneYRun.rename,e,Option.map_some,R5ZTipOrder.Y.install h (Table.map_iff.mp e).length_eq]

open R5ZZoneBTRun in
theorem regular_frames (l : List (Tip BTBMS.Forest)) (d : All (Valid ordinary).tip l) (n : ℕ) :
    Frames (regular l d n) bFace where
  model := Heads.ordinary_model
  codec := rfl
  support _ := rfl
  valid _ h := safe h.1
  native _ h := R5ZZoneBTRun.native h.1
  live x _ i := by obtain ⟨_,e⟩ := positive x _ i;contradiction
  back _ h := R5ZTipOrder.back (safe h.1)
  run x _ k ys e := by
    change (values x).mapM (Codec.forests.rename k) = some ys at e
    change R5ZZoneBTRun.rename k x = R5ZTipCompress.BT.frame.install (R5ZTipCompress.BT.frame.body x) ys
    rw [R5ZZoneBTRun.rename,e,Option.bind_some,R5ZTipCompress.BT.install_body]

theorem Frames.leaves (f : Frames A F) :
    A.code.headLeaves = fun x => (F.q.support x).filterMap F.c.index := by
  funext x
  change (A.C.directory (A.side.F.values x)).filterMap A.C.index = _
  rw [f.support,f.codec]

theorem Frames.repaint (f : Frames A F) (old : ∀ i < m, π i = i) (strict : StrictMono π)
    (o : A.Ordered as) (p : A.Ordered l) (s : Slots m M (as.map A.cost) (l.map A.cost) π)
    (a : A.Image m as x w h) (b : A.Image M l x w u) : F.rename (relabel F.c π) h = some u := by
  have r : (A.side.F.values h).mapM (A.C.rename (relabel A.C π)) = some (A.side.F.values u) := by
    obtain ⟨d,e⟩ := List.forall₂_iff_get.mp a.actual
    obtain ⟨g,j⟩ := List.forall₂_iff_get.mp b.actual
    refine Table.map_iff.mpr (List.forall₂_iff_get.mpr ⟨d.symm.trans g,?_⟩)
    intro i q k
    have z : i < w.length := by omega
    obtain ⟨_,v,t⟩ := e i z q
    obtain ⟨_,v',t'⟩ := j i z k
    have c : Covered A.pool w[i] := fun _ m => a.cover (List.mem_flatMap.mpr ⟨_,List.getElem_mem z,m⟩)
    obtain rfl := (shape_same A.native.sound A.good v v' c c).2.mp rfl
    exact link A.native.ready old strict (Book.sorted o) (Book.sorted p) s t t'
  rw [← f.codec,f.run _ a.valid _ _ r,a.frame,b.back]

omit [SizeOf X] in
/-- 严增重标已经在全体实际出现的 ε 叶上有定义。 -/
theorem fin_rename (c : F.Model N) (a : F.Fin h) (s : StrictMono π)
    (r : F.rename (relabel F.c π) h = some u) : F.Fin u := by
  obtain ⟨_,e,g,t⟩ := c.law.run _ a.1 _ (on_tags c.ready.toCorrect a.2 s)
  obtain rfl := Option.some.inj (e.symm.trans r)
  refine ⟨g,?_⟩
  intro y j
  obtain ⟨x,i,k⟩ := Table.memberRight (Table.map_iff.mp t) j
  obtain ⟨l,rfl⟩ := a.2 _ i
  exact ⟨π l,Option.some.inj (k.symm.trans (tag c.ready.toCorrect _ _))⟩
end R5ZTipExtend
