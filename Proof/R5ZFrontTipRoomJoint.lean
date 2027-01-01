import R5ZFrontTipRoomCompare

/-! 两枚偶头的共同扩表与实际槽号。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipOrder (Book Repaint Preserves tips Shift Same)
open R5ZTipStruct (Tip Packet fresh fresh_le)
open R5ZTipExtend (Below)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {h : Option X} {k : Option Z}
  {f : X → Option Z} {g : Z → Option X} {m n M : ℕ} {R : Tip X → Tip Z → Prop}
  {as cs l : List (Tip X)} {bs ds t : List (Tip Z)}

omit [LinearOrder X] [LinearOrder Z] [SizeOf X] [SizeOf Z] in
/-- 每个本次高槽均在两侧旧号之后。两侧的同一下标可以指向不同对象。 -/
theorem reserved {π : ℕ → ℕ} {old other : List ℕ} (w : fresh old ≤ m) (v : fresh other ≤ M)
    (u : m ≤ M) (s : Shift m M as bs l t π) (eq : as.length = bs.length) :
    (∀ i ∈ old, π i = i) ∧ ∀ j < as.length, ∀ i ∈ old ++ other, i < π (m+j) := by
  refine ⟨fun i e => s.old _ (fresh_le.mp w i e),?_⟩
  intro j a i e
  obtain ⟨_,b,_⟩ := s.high j _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem (by omega))
  rw [b]
  have r := (List.mem_append.mp e).elim (fun z => (fresh_le.mp w i z).trans_le u) (fresh_le.mp v i)
  omega

/-- 反向一份保留原顺序。字典选定后，允许任意更大的共同起点。 -/
theorem joint {x u : X} {y v : Z} {w q : List (Packet X)} {z r : List (Packet Z)}
    (pair : Frontier.Pair F D F.Fin D.Fin f g (J F h) (J D k))
    (a : Repaint A B (Below (J F h) f) m x w y z as bs)
    (b : Repaint B A (Below (J D k) g) n v r u q ds cs)
    (o : A.Ordered as) (p : B.Ordered ds)
    (pres : Preserves (tips A.side) (tips B.side) R)
    (e : List.Forall₂ R as bs) (d : List.Forall₂ R cs ds) :
    ∃ l t, A.Ordered l ∧ B.Ordered t ∧ List.Forall₂ R l t ∧
      ∀ M ≥ max m n, ∃ π σ i j i' j', Shift m M as bs l t π ∧ Shift n M ds cs t l σ ∧
        A.Image M l x w i ∧ B.Image M t y z j ∧ A.Image M l u q i' ∧ B.Image M t v r j' ∧
        Below (J F h) f i j ∧ Below (J D k) g j' i' ∧ Tracks F D i j ∧ Tracks D F j' i' ∧
        Same (· < ·) (· < ·) i i' j j' := by
  obtain ⟨l,t,h',k',rel,il,ic⟩ := R5ZTipOrder.table pres e d o.1
    (fun _ i => a.dst.1.covers ((a.right _).mp i))
    (fun _ i => b.dst.1.covers ((b.right _).mp i)) p.1
  refine ⟨l,t,h',k',rel,?_⟩
  intro M bound
  obtain ⟨left,right⟩ := max_le_iff.mp bound
  obtain ⟨π,s⟩ := R5ZTipOrder.shift o h' (R5ZTipOrder.extend pres e rel il).1 e.length_eq left
  have ext := (R5ZTipOrder.extend pres d rel ic).1
  have rev : R5ZTipOrder.Extends ds cs t l := by
    intro i a b j k
    obtain ⟨z,c,d⟩ := ext i b a k j
    exact ⟨z,d,c⟩
  obtain ⟨σ,u⟩ := R5ZTipOrder.shift p k' rev d.length_eq.symm right
  have back (y x) (v : Below (J D k) g y x) : Below (J F h) f x y :=
    ⟨(pair.back.result v.1 v.2).1,pair.redo _ v.1 _ v.2⟩
  obtain ⟨i,j,a₁,a₂,g₁⟩ := a.common pres e h' k' rel il left
  obtain ⟨i',j',b₁,b₂,g₂⟩ := (reverse b back).common pres d h' k' rel ic right
  have v' : Below (J D k) g j' i' := ⟨(pair.send.result g₂.1 g₂.2).1,pair.undo _ g₂.1 _ g₂.2⟩
  exact ⟨π,σ,i,j,i',j',s,u,a₁,a₂,b₁,b₂,g₁,v',(pair.send.result g₁.1 g₁.2).2,
    (pair.back.result v'.1 v'.2).2,R5ZTipExtend.preserves pair.send g₁ g₂⟩

open R5ZTipStruct (stage batch Pass Scope grows)
open R5ZTipOrder (Local trace)

/-- 由实际四式提取 joint 的一份输入。对子批升预算，不改变偶头的起点。 -/
theorem call {j x w y z u v log} {G : X → Z → Prop} {s : Pass X Z} {p : Scope X}
    (pres : Preserves (· < ·) (· < ·) G) (a : Local A B G s p m) (ok : p.tip (.even j x w))
    (read : A.code.compressTip m j x w = some (u,as))
    (go : batch (stage A.code B.code s m n).convertTip as = some (log,bs))
    (run : s.head u = some v) (write : B.code.expandTip m j v bs = some (y,z))
    (large : n ≤ M) : Repaint A B G m x w y z as bs ∧ A.Ordered as ∧
      List.Forall₂ (trace A B G M).tip as bs := by
  have e := a.even ok read go run write
  obtain ⟨uu,aa,r,o,_⟩ := Book.packed e.src j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.read.symm.trans read))
  have rel : List.Forall₂ (trace A B G M).tip aa bs := R5ZTipOrder.batch_rel
    (a:=p.tip) (fun i m => a.atom ok i ((r.cover i).mp m)) ((grows large).tip.batch _ _ go)
    (fun t i => (R5ZTipOrder.runs pres a M).tip t i)
  exact ⟨R5ZTipOrder.entry e read write rel (R5ZTipOrder.preserves A B pres M).tip,o,rel⟩

/-- 两次相反方向的真实偶头调用。共同字典与重装结果全部在结论中。 -/
theorem joint_calls {j j' x w y z u q v r i o i' o' log log'} {l₁ l₂ : ℕ}
    {s : Pass X Z} {s' : Pass Z X} {p : Scope X} {p' : Scope Z}
    (pair : Frontier.Pair F D F.Fin D.Fin f g (J F h) (J D k))
    (a : Local A B (Below (J F h) f) s p m) (ok : p.tip (.even j x w))
    (read : A.code.compressTip m j x w = some (i,as))
    (go : batch (stage A.code B.code s m l₁).convertTip as = some (log,bs))
    (run : s.head i = some o) (write : B.code.expandTip m j o bs = some (y,z))
    (b : Local B A (Below (J D k) g) s' p' n) (ok' : p'.tip (.even j' v r))
    (read' : B.code.compressTip n j' v r = some (i',ds))
    (go' : batch (stage B.code A.code s' n l₂).convertTip ds = some (log',cs))
    (run' : s'.head i' = some o') (write' : A.code.expandTip n j' o' cs = some (u,q)) :
    ∃ l t, A.Ordered l ∧ B.Ordered t ∧ List.Forall₂ (trace A B (Below (J F h) f) (max l₁ l₂)).tip l t ∧
      ∀ M ≥ max m n, ∃ π σ i j i' j', Shift m M as bs l t π ∧ Shift n M ds cs t l σ ∧
        A.Image M l x w i ∧ B.Image M t y z j ∧ A.Image M l u q i' ∧ B.Image M t v r j' ∧
        Below (J F h) f i j ∧ Below (J D k) g j' i' ∧ Tracks F D i j ∧ Tracks D F j' i' ∧
        Same (· < ·) (· < ·) i i' j j' := by
  have pres := R5ZTipExtend.preserves pair.send
  obtain ⟨x₁,o₁,e₁⟩ := call pres a ok read go run write (le_max_left l₁ l₂)
  obtain ⟨x₂,o₂,e₂⟩ := call (R5ZTipExtend.preserves pair.back) b ok' read' go' run' write'
    (le_max_right l₁ l₂)
  have back (y x) (v : Below (J D k) g y x) : Below (J F h) f x y :=
    ⟨(pair.back.result v.1 v.2).1,pair.redo _ v.1 _ v.2⟩
  exact joint pair x₁ x₂ o₁ o₂ (R5ZTipOrder.preserves A B pres _).tip e₁
    (transpose e₂ (turn B A back _).1)
end R5ZFrontTipRoom
