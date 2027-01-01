import R5ZTipTailsNative

/-! `change` 的实际参数。不要求 `kids` 为空，也不要求旧名填满区间。 -/
namespace R5ZTipTails
open R5Z.Cantor
open R5ZTipStruct (Tip Tree Packet Pass Scope Law stage fresh fresh_le resolveTrees)
open R5Z.Cantor.Codec (words forests word_ready forest_ready)
open BTBMS (Forest)
open Weak (Word)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
  {a : R5ZTipStruct.Codec α} {b : R5ZTipStruct.Codec β} {x : α} {m n : ℕ}
  {p : Scope α} {f : α → Option β} {g : β → Option α}

theorem bounded (c : C.Ready N) (s : N.point) (m : ℕ) :
    (∀ z ∈ leaves (C.read (N.raw s)).term, ∃ i < m, C.tag i = z) ↔
    Tail N (N.raw s) ∧ fresh ((C.directory [N.raw s]).filterMap C.index) ≤ m := by
  constructor
  · intro h
    have k : Tail N (N.raw s) := (domain c.toCorrect _).mpr (by
      intro z u; obtain ⟨i,_,rfl⟩ := h _ u; exact ⟨i,rfl⟩)
    refine ⟨k,fresh_le.mpr ?_⟩
    intro i u
    rw [index_mem c.toCorrect (dictionary c k),singleton_mem] at u
    obtain ⟨j,l,e⟩ := h _ u
    rwa [← c.toCorrect.tag_inj e]
  rintro ⟨h,l⟩ z u
  obtain ⟨i,rfl⟩ := (domain c.toCorrect s).mp h _ u
  exact ⟨i,fresh_le.mp l _ (by rw [index_mem c.toCorrect (dictionary c h),singleton_mem];exact u),rfl⟩

theorem small (c : C.Ready N) (d : D.Ready M)
    (sa : a.leaves = fun x => (C.directory [x]).filterMap C.index)
    (sb : b.leaves = fun y => (D.directory [y]).filterMap D.index)
    (h : ∀ {kids v}, p.packet (.mk kids v) → Tail N v) :
    ∀ {kids v}, p.packet (.mk kids v) → ∃ y, C.changeSmall D v = some y ∧
      D.changeSmall C y = some v ∧ ∀ i, i ∈ a.leaves v ↔ i ∈ b.leaves y := by
  intro kids v r
  obtain ⟨y,e,k,_,_,_,i,_⟩ := change c d (h r)
  exact ⟨y,e,k,by simp only [sa,sb,i,implies_true]⟩

theorem smallY {a : R5ZTipStruct.Codec Word} {b : R5ZTipStruct.Codec Forest} {p : Scope Word}
    (sa : a.leaves = fun x => (words.directory [x]).filterMap words.index)
    (sb : b.leaves = fun y => (forests.directory [y]).filterMap forests.index)
    (h : ∀ {kids v}, p.packet (.mk kids v) → Tail Y v) :
    ∀ {kids v}, p.packet (.mk kids v) → ∃ y, words.changeSmall forests v = some y ∧
      forests.changeSmall words y = some v ∧ ∀ i, i ∈ a.leaves v ↔ i ∈ b.leaves y :=
  small word_ready forest_ready sa sb h

theorem smallB {a : R5ZTipStruct.Codec Forest} {b : R5ZTipStruct.Codec Word} {p : Scope Forest}
    (sa : a.leaves = fun x => (forests.directory [x]).filterMap forests.index)
    (sb : b.leaves = fun y => (words.directory [y]).filterMap words.index)
    (h : ∀ {kids v}, p.packet (.mk kids v) → Tail B v) :
    ∀ {kids v}, p.packet (.mk kids v) → ∃ y, forests.changeSmall words v = some y ∧
      words.changeSmall forests y = some v ∧ ∀ i, i ∈ a.leaves v ↔ i ∈ b.leaves y :=
  small forest_ready word_ready sa sb h

/- 双宿主和收费头组成的任意深森林可以完全绕开压头条件。 -/
mutual
inductive PlainTip (N : Names α) : Tip α → Prop where
  | dual : PlainTip N .dual
  | odd {j c h} (paid : ∀ r ∈ c, PlainPacket N r.2) (high : ∀ t ∈ h, PlainTree N t) :
      PlainTip N (.odd j c h)
inductive PlainTree (N : Names α) : Tree α → Prop where
  | mk {t l} (tip : PlainTip N t) (low : PlainPacket N l) : PlainTree N (.mk t l)
inductive PlainPacket (N : Names α) : Packet α → Prop where
  | mk {kids v} (children : ∀ t ∈ kids, PlainTree N t) (tail : Tail N v) : PlainPacket N (.mk kids v)
end

theorem plain_law (c : C.Ready N) (d : D.Ready M)
    (sa : a.leaves = fun x => (C.directory [x]).filterMap C.index)
    (sb : b.leaves = fun y => (D.directory [y]).filterMap D.index) :
    Law a b ⟨C.changeSmall D,f⟩ ⟨D.changeSmall C,g⟩
      ⟨PlainTip N,PlainTree N,PlainPacket N,fun _ => False,fun _ _ => False⟩
      ⟨PlainTip M,PlainTree M,PlainPacket M,fun _ => False,fun _ _ => False⟩ m where
  tree := by rintro _ _ ⟨i,j⟩; exact ⟨i,j⟩
  kids := by rintro _ _ ⟨k,_⟩; exact k
  charges := by intro j c h v; cases v with | odd k _ => exact k
  high := by intro j c h v; cases v with | odd _ k => exact k
  atom := by intro k x w h; cases h
  small := small c d sa sb (by rintro _ _ ⟨_,u⟩; exact u)
  pack := by intro k x w h; cases h
  head := by intro x h; cases h
  order := by intro k x w h; cases h
  unpack := by intro k x names h; cases h

open R5ZTipStruct (Out batch seq tipStep crossStep changeStep forest Stage)

section
omit [LinearOrder α] [LinearOrder β]
theorem empty_batch {X Y : Type} {u v : X → Out α β Y}
    (h : ∀ x y, u x = some ([],y) → v x = some ([],y))
    (xs : List X) (ys : List Y) (e : batch u xs = some ([],ys)) : batch v xs = some ([],ys) := by
  induction xs generalizing ys with
  | nil => rw [R5ZTipStruct.batch_nil] at e ⊢; exact e
  | cons x l ih =>
    obtain ⟨r,s,y,z,k,i,d,rfl⟩ := R5ZTipStruct.unbatch e
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp d.symm
    exact R5ZTipStruct.batch_cons (h _ _ k) (ih z i)

/-- 无压头调用的成功分支与起点无关，连较小的成功预算也适用。 -/
theorem empty_stage (a : R5ZTipStruct.Codec α) (b : R5ZTipStruct.Codec β)
    (f : Pass α β) (m k n : ℕ) :
    (∀ t y, (stage a b f m n).convertTip t = some ([],y) →
      (stage a b f k n).convertTip t = some ([],y)) ∧
    (∀ t y, (stage a b f m n).cross t = some ([],y) → (stage a b f k n).cross t = some ([],y)) ∧
    (∀ t y, (stage a b f m n).change t = some ([],y) → (stage a b f k n).change t = some ([],y)) := by
  induction n with
  | zero => exact ⟨fun _ _ e => e,fun _ _ e => e,fun _ _ e => e⟩
  | succ n ih =>
    let s := stage a b f m n
    let z := stage a b f k n
    have price : ∀ x y, s.price x = some ([],y) → z.price x = some ([],y) := by
      intro x y e
      obtain ⟨⟨r,p⟩,g,u⟩ := Option.map_eq_some_iff.mp e
      cases u
      simp only [Stage.price,z,ih.2.2 _ _ g,Option.map_some]
    refine ⟨?_,?_,?_⟩
    · rintro (_|⟨j,c,h⟩|⟨i,x,w⟩) y e
      · exact e
      · obtain ⟨r,d,v,l,p,q,t⟩ := R5ZTipStruct.read_odd (a := a) (b := b) (f := f)
          (m := m) (s := s) e
        obtain ⟨u,rfl⟩ := Prod.mk.inj t
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp u.symm
        change tipStep a b f k z (.odd j c h) = _
        simp [tipStep,seq,empty_batch price _ _ p,z,empty_batch ih.2.1 _ _ q]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩ := R5ZTipStruct.read_even (a := a) (b := b) (f := f)
        (m := m) (s := s) e
      simp at t
    · rintro ⟨t,l⟩ y e
      obtain ⟨r,d,v,j,p,q,w⟩ := R5ZTipStruct.read_cross (s := s) e
      obtain ⟨u,rfl⟩ := Prod.mk.inj w
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp u.symm
      change crossStep z (.mk t l) = _
      simp [crossStep,seq,z,ih.1 _ _ p,ih.2.2 _ _ q]
    · rintro ⟨kids,x⟩ y e
      obtain ⟨r,d,v,p,q,w⟩ := R5ZTipStruct.read_change (f := f) (s := s) e
      cases w
      change changeStep f z (.mk kids x) = _
      simp [changeStep,seq,z,empty_batch ih.2.1 _ _ p,q]

end

/-- 无压头时两边的 `resolve` 可独立取任意总头。支撑逐项等价，调用记录恒空。 -/
theorem plain_resolve [SizeOf α] (c : C.Ready N) (d : D.Ready M)
    (sa : a.leaves = fun x => (C.directory [x]).filterMap C.index)
    (sb : b.leaves = fun y => (D.directory [y]).filterMap D.index)
    (f : α → Option β) (g : β → Option α) (h : α) (z : β)
    {l : List (Tree α)} (ok : ∀ t ∈ l, PlainTree N t) (lt : sizeOf l < n) :
    ∃ out, resolveTrees a b ⟨C.changeSmall D,f⟩ h n l = some ([],out) ∧
      resolveTrees b a ⟨D.changeSmall C,g⟩ z n out = some ([],l) ∧
      ∀ i, i ∈ l.flatMap (Tree.support a.leaves) ↔ i ∈ out.flatMap (Tree.support b.leaves) := by
  obtain ⟨r,y,e,k,u,v⟩ := R5ZTipStruct.round_forest
    (plain_law (f := f) (g := g) (m := fresh (a.headLeaves h)) c d sa sb) ok lt
  have nil : r = [] := by
    cases r with
    | nil => rfl
    | cons x xs => exact False.elim (u x List.mem_cons_self).1
  subst r
  refine ⟨y,e,?_,v⟩
  exact empty_batch (empty_stage b a _ (fresh (a.headLeaves h)) (fresh (b.headLeaves z)) n).2.1 _ _ k

end R5ZTipTails
