import R5ZFrontTipRoomNative

/-! 机器成功时只在单个字典内换键。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBook
open R5Z.Cantor R5ZTipCompress
open R5ZTipStruct (Tip Packet Tree Grade Packed collect)
open R5ZTipOrder (Book All Valid tips)
variable {X : Type} {a : Tip X → ℕ} {m n : ℕ} {p : Packet X} {w : List (Packet X)}
  {t : Named ℕ X} {ts : List (Named ℕ X)} {as : List (Tip X)}

theorem flattened (r : flattenAt a n p = some t) : Shape a p t ∧ t.height ≤ n := by
  induction n generalizing p t with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨l,x⟩ := p
    change flattenStep a (flattenAt a n) _ = _ at r
    cases l with
    | nil => cases r; exact ⟨.tail _,Nat.succ_le_succ (Nat.zero_le _)⟩
    | cons h l =>
      obtain ⟨u,q⟩ := h
      simp only [flattenStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at r
      obtain ⟨_,s,_,v,rfl⟩ := r
      exact ⟨.node u (ih s).1 (ih v).1,Nat.succ_le_succ (max_le (ih s).2 (ih v).2)⟩

theorem fetched {i} {t' : Tip X} (r : fetch a as i = some t') : t' ∈ as := by
  obtain ⟨_,_,g,_⟩ := List.lookup_eq_some_iff.mp r
  have h : (i,t') ∈ as.map (fun v => (a v,v)) := by rw [g];simp
  obtain ⟨_,m,e⟩ := List.mem_map.mp h
  exact (Prod.mk.inj e).2 ▸ m

/-- 解名不会产生表外子头。仅用解名的实际成功，不用字典无碰撞。 -/
theorem rebuilt [SizeOf X] (r : rebuildAt (fetch a as) n t = some p) :
    R5ZTipOrder.Covered as p ∧ ∀ d, sizeOf p < d → rebuildAt (fetch a as) d t = some p := by
  induction n generalizing p t with
  | zero => contradiction
  | succ n ih =>
    change rebuildStep (fetch a as) (rebuildAt _ n) _ = _ at r
    cases t with
    | tail x =>
      cases r
      refine ⟨by simp [R5ZTipOrder.Covered,Packet.walk],?_⟩
      rintro (_|d) h
      · omega
      rfl
    | node i s t =>
      simp only [rebuildStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at r
      obtain ⟨h,e,l,f,⟨k,y⟩,g,rfl⟩ := r
      refine ⟨R5ZTipOrder.covered_push.mpr ⟨fetched e,(ih f).1,(ih g).1⟩,?_⟩
      rintro (_|d) b
      · omega
      rw [R5ZTipCompress.push,Packet.mk.sizeOf_spec,List.cons.sizeOf_spec,Tree.mk.sizeOf_spec] at b
      change rebuildStep (fetch a as) (rebuildAt (fetch a as) d) (.node i s t) = _
      rw [rebuildStep,e,(ih f).2 d (by omega),(ih g).2 d (by rw [Packet.mk.sizeOf_spec];omega)]
      rfl

variable [LinearOrder X] [SizeOf X] {A : Book X} {x u : X} {j : Grade}

def Sorted (S : R5ZTipOrder.Side X) (a : Tip X → ℕ) (l : List (Tip X)) :=
  ∀ i ∈ l, ∀ j ∈ l, tips S i j → a i < a j

theorem unpacked (e : (codec A.C A.side.F a n).expandTip m j u as = some (x,w)) :
    A.side.F.body u = x ∧ (A.side.F.values u).length = w.length ∧ collect w ⊆ as ∧
    ∀ d, sizeOf w < d → (codec A.C A.side.F a d).expandTip m j u as = some (x,w) := by
  change expandTip A.C A.side.F a n m j u as = _ at e
  simp only [expandTip,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨l,s,v,r,q⟩ := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  have g := Table.map_iff.mp r
  refine ⟨rfl,(Table.map_iff.mp s).length_eq.trans g.length_eq,?_,?_⟩
  · intro t i
    obtain ⟨p,h,k⟩ := List.mem_flatMap.mp i
    obtain ⟨_,_,z⟩ := Table.memberRight g h
    exact (rebuilt z).1 k
  intro d b
  have h : l.mapM (rebuildAt (fetch a as) d) = some v := by
    refine Table.map_iff.mpr ?_
    obtain ⟨len,k⟩ := List.forall₂_iff_get.mp g
    exact List.forall₂_iff_get.mpr ⟨len,fun _ i j => (rebuilt (k _ i j)).2 _
      ((List.sizeOf_lt_of_mem (List.getElem_mem j)).trans b)⟩
  change expandTip A.C A.side.F a d m j u as = _
  simp [expandTip,s,h]

theorem expand (e : (codec A.C A.side.F a n).expandTip m j u as = some (x,w))
    (sep : Separate a as) (sub : as ⊆ A.pool) (d : sizeOf w < A.fuel) :
    A.code.expandTip m j u as = some (x,w) :=
  (R5ZFrontTipRoom.expand sep sub j m u).symm.trans ((unpacked (A:=A) e).2.2.2 _ d)

/-- 从成功的 flatten 取真实高度，以小池上的 Image 对齐机器的原深度。 -/
theorem oldDepth (k : R5ZFrontTipRoom.Keys A a) (o : A.Ordered as)
    (c : ∀ i, i ∈ as ↔ i ∈ collect w) (img : A.Image m as x w u)
    (eq : w.mapM (flattenAt a n) = some ts) (j : Grade) :
    Packed (codec A.C A.side.F a n) m j x w u as := by
  have g := Table.map_iff.mp eq
  refine packed A.native.ready A.side.F j (k.sorted o) c (ts:=ts) ?_ ?_ ?_ img.back img.frame rfl
  · obtain ⟨l,h⟩ := List.forall₂_iff_get.mp g
    exact List.forall₂_iff_get.mpr ⟨l,fun _ i j => (flattened (h _ i j)).1⟩
  · intro t i
    obtain ⟨_,_,r⟩ := Table.memberRight g i
    exact (flattened r).2
  obtain ⟨len,s⟩ := List.forall₂_iff_get.mp g
  obtain ⟨len',t⟩ := List.forall₂_iff_get.mp img.actual
  refine List.forall₂_iff_get.mpr ⟨len.symm.trans len',?_⟩
  intro i l r
  have h : i < w.length := by omega
  obtain ⟨_,b,layer,⟨v,f⟩,d,e⟩ := t _ h r
  obtain ⟨v',p⟩ := R5ZFrontTipRoom.assign b (flattened (s _ h l)).1 (fun _ mem =>
    (c _).mpr (List.mem_flatMap.mpr ⟨_,List.getElem_mem h,mem⟩)) o k v
  exact ⟨layer,⟨v',p ▸ f⟩,d,e⟩

theorem compress (e : (codec A.C A.side.F a n).compressTip m j x w = some (u,as))
    (ord : Sorted A.side a (collect w)) (src : A.Admits m x w) :
    A.code.compressTip m j x w = some (u,as) ∧ ∀ i, i ∈ as ↔ i ∈ collect w := by
  let D : Book X := { A with pool := collect w, good := fun _ i => A.good _ (src.1.covers i) }
  have ready : D.Admits m x w := ⟨{ src.1 with covers := List.Subset.refl _ },src.2⟩
  obtain ⟨h,l,p,o,img,_⟩ := Book.packed ready j
  have k : R5ZFrontTipRoom.Keys D A.cost := fun _ i _ g =>
    R5ZFrontTipRoom.cost A _ (src.1.covers i) _ (src.1.covers g)
  have f := R5ZFrontTipRoom.recode k o p.cover img src.1.budget j
  have shape : ∃ ts, w.mapM (flattenAt a n) = some ts := by
    change compressTip A.C A.side.F a n m j x w = _ at e
    simp only [compressTip,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨_,_,_,g,_⟩ := e
    exact ⟨_,g⟩
  obtain ⟨_,r⟩ := shape
  have s := oldDepth (A:=D) ord o p.cover img r j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (s.read.symm.trans e))
  exact ⟨f.read,p.cover⟩
end R5ZFrontBook
