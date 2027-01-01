import R5ZTipRoomEntry

namespace R5ZTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Tip Tree Packet fresh collect tails Scope)
open R5ZTipOrder (Book All)
open R5ZTipExtend (Frames)
open R5ZHullDescent (U Native)
open R5ZTipDepth (Machine inner scan)
set_option maxHeartbeats 2200000
variable {X Z : Type} [LinearOrder X] [SizeOf X] {F : Face X} {N : Names X} {c d h : X} {m : ℕ}
  {A : LiftRun X} {D : LiftRun Z} {S : X → Prop} {P : Machine X Z} {E : Book X}

section
variable (E : Book X) (F : Face X) (c d : X) (m : ℕ)

/- 只核来源。偶头的旧尾覆盖留给整座森林一次核验。 -/
mutual
inductive GoodTip : Tip X → Prop
  | dual : GoodTip .dual
  | odd {i fees high} (prices : ∀ p ∈ fees, GoodPacket p.2)
      (kids : ∀ t ∈ high, GoodTree t) : GoodTip (.odd i fees high)
  | even {k x w} (src : E.Admits m x w)
      (test : tails E.code.leaves w ⊆ E.code.headLeaves c →
        ∀ h as, E.code.compressTip m k x w = some (h,as) → F.real h ∧ Short F c d m h)
      (atoms : ∀ t ∈ collect w, GoodTip t) : GoodTip (.even k x w)
inductive GoodTree : Tree X → Prop
  | mk {t p} (a : GoodTip t) (b : GoodPacket p) : GoodTree (.mk t p)
inductive GoodPacket : Packet X → Prop
  | mk {ts x} (a : ∀ t ∈ ts, GoodTree t) (b : R5ZTipTails.Tail E.N x) : GoodPacket (.mk ts x)
end

noncomputable def scope : Scope X where
  tip t := GoodTip E F c d m t ∧ t.support E.code.leaves ⊆ E.code.headLeaves c
  tree t := GoodTree E F c d m t ∧ t.support E.code.leaves ⊆ E.code.headLeaves c
  packet t := GoodPacket E F c d m t ∧ t.support E.code.leaves ⊆ E.code.headLeaves c
  entry := Short F c d m
  less := R5ZTipOrder.tips E.side
end

/-- 可用已有的本侧比较核定联合压名条件。旧尾覆盖由 scope 逐层传入。 -/
theorem good_of_lt (b : Frames E F) (v : F.Fin c) (e : F.dense c = some d)
    (width : fresh (E.code.headLeaves c) ≤ m) {k x w} (src : E.Admits m x w)
    (test : ∀ h as, E.code.compressTip m k x w = some (h,as) → F.real h ∧ h < c)
    (atoms : ∀ u ∈ collect w, GoodTip E F c d m u) : GoodTip E F c d m (.even k x w) := by
  refine .even src ?_ atoms
  intro sub h as read
  obtain ⟨j,l⟩ := test h as read
  obtain ⟨r,p⟩ := finite b src read j
  exact ⟨j,(compare b.model v e (((R5ZTipTails.head_width b.model v b.leaves).2.2 m).mp width)
    r (old_tags b v r p sub)).mpr l⟩

open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
open R5ZHeadWF (yFace bFace)
open R5ZTipDescent (Cut)
open R5ZTipStruct (Grade)

/-- 真前缀只核本侧形状。覆盖由整座森林提供。 -/
theorem prefixY {E : Book Word} (b : Frames E yFace) {c d x h : Word} {m : ℕ}
    {w : List (Packet Word)} {k : Grade} {as : List (Tip Word)}
    (v : yFace.Fin c) (e : yFace.dense c = some d) (width : fresh (E.code.headLeaves c) ≤ m)
    (src : E.Admits m x w) (read : E.code.compressTip m k x w = some (h,as)) (cut : Cut h c)
    (atoms : ∀ u ∈ collect w, GoodTip E yFace c d m u) : GoodTip E yFace c d m (.even k x w) := by
  refine good_of_lt b v e width src ?_ atoms
  intro i js r
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans read))
  exact R5ZTipDescent.prefixY v.1 cut

theorem prefixB {E : Book Forest} (b : Frames E bFace) {c d x h : Forest} {m : ℕ}
    {w : List (Packet Forest)} {k : Grade} {as : List (Tip Forest)}
    (v : bFace.Fin c) (e : bFace.dense c = some d) (width : fresh (E.code.headLeaves c) ≤ m)
    (src : E.Admits m x w) (read : E.code.compressTip m k x w = some (h,as)) (cut : Cut h.cols c.cols)
    (atoms : ∀ u ∈ collect w, GoodTip E bFace c d m u) : GoodTip E bFace c d m (.even k x w) := by
  refine good_of_lt b v e width src ?_ atoms
  intro i js r
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans read))
  exact R5ZTipDescent.prefixB v.1 cut

theorem tree {t q} (i : (scope E F c d m).tree (.mk t q)) : (scope E F c d m).tip t ∧ (scope E F c d m).packet q := by
  obtain ⟨⟨a,b⟩,s⟩ := i
  rw [Tree.support] at s
  exact ⟨⟨a,fun _ j => s (List.mem_append_left _ j)⟩,⟨b,fun _ j => s (List.mem_append_right _ j)⟩⟩

theorem kids {ts x} (i : (scope E F c d m).packet (.mk ts x)) : All (scope E F c d m).tree ts := by
  obtain ⟨⟨a,_⟩,s⟩ := i
  rw [Packet.support,← List.flatMap_def] at s
  exact fun t j => ⟨a _ j,fun _ z => s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,j,z⟩))⟩

theorem odd {j fees high} (i : (scope E F c d m).tip (.odd j fees high)) :
    (∀ u ∈ fees, (scope E F c d m).packet u.2) ∧ All (scope E F c d m).tree high := by
  obtain ⟨a,s⟩ := i
  cases a with
  | odd b e =>
    rw [Tip.support,← List.flatMap_def,← List.flatMap_def] at s
    constructor
    · rintro ⟨k,q⟩ l
      refine ⟨b _ l,fun _ z => s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,l,?_⟩))⟩
      rw [R5ZTipStruct.chargeSupport];exact z
    exact fun t l => ⟨e _ l,fun _ z => s (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,l,z⟩))⟩

theorem even {k x w} (i : (scope E F c d m).tip (.even k x w)) :
    E.Admits m x w ∧ (∀ h as, E.code.compressTip m k x w = some (h,as) → F.real h ∧ Short F c d m h) ∧
    tails E.code.leaves w ⊆ E.code.headLeaves c ∧ All (scope E F c d m).tip (collect w) := by
  obtain ⟨a,s⟩ := i
  cases a with
  | even b e l =>
    rw [Tip.support,← List.flatMap_def] at s
    have z := R5ZTipStruct.zones_split E.code.leaves w
    have sub : tails E.code.leaves w ⊆ E.code.headLeaves c := fun _ j => s ((z _).mpr (.inl j))
    exact ⟨b,e sub,sub,
      fun t j => ⟨l _ j,fun _ u => s ((z _).mpr (.inr ⟨t,j,u⟩))⟩⟩

/-- 在一次给定的扫描深度上同时覆盖所有互递归入口。 -/
theorem scan_at (a : Native A D F N S) (b : Frames E F) (v : F.Fin c) (t : A.stable c = true)
    (e : F.dense c = some d) (width : fresh (E.code.headLeaves c) ≤ m) (n : ℕ) :
    let s := scope E F c d m
    let f := scan E.code m n
    let ok := fun h => F.Fin h ∧ h < c ∧ R5ZHullDescent.Below F d h ∧ Domain A F d h
    (∀ tip, s.tip tip → All ok (f.tip tip)) ∧ (∀ tr, s.tree tr → All ok (f.tree tr)) ∧
      (∀ q, s.packet q → All ok (f.packet q)) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intro _ _ _ j <;> contradiction
  | succ n ih =>
    obtain ⟨it,ir,ip⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro (_|⟨j,fees,high⟩|⟨k,x,w⟩) l h i
      · contradiction
      · obtain ⟨u,r⟩ := odd l
        change h ∈ fees.flatMap (fun q => (scan E.code m n).packet q.2) ++ high.flatMap (scan E.code m n).tree at i
        rcases List.mem_append.mp i with f|f
        · obtain ⟨q,z,y⟩ := List.mem_flatMap.mp f
          exact ip _ (u _ z) _ y
        obtain ⟨q,z,y⟩ := List.mem_flatMap.mp f
        exact ir _ (r _ z) _ y
      obtain ⟨src,test,sub,atoms⟩ := even l
      obtain ⟨u,as,p,_⟩ := Book.packed src k
      obtain ⟨real,short⟩ := test _ _ p.read
      change h ∈ (R5ZTipDepth.next E.code m (scan E.code m n)).tip (.even k x w) at i
      simp only [R5ZTipDepth.next,p.read,List.mem_append,List.mem_flatMap,List.mem_singleton] at i
      rcases i with ⟨q,z,y⟩|rfl
      · exact it _ (atoms _ ((p.cover q).mp z)) _ y
      exact placed a b v t e width src p.read real sub short
    · rintro ⟨u,q⟩ l h i
      exact (List.mem_append.mp i).elim (it _ (tree l).1 _) (ip _ (tree l).2 _)
    rintro ⟨ts,x⟩ l h i
    obtain ⟨q,z,y⟩ := List.mem_flatMap.mp i
    exact ir _ (kids l _ z) _ y

/-- 允许逐次选书，但须与机器的实际来源编码相符。读失败没有来源条件。 -/
def Read (P : Machine X Z) (F : Face X) (c d : X) :=
  ∀ ts, P.read c = some ts → ∃ E : Book X, Frames E F ∧ P.src = E.code ∧
    All (GoodTree E F c d (fresh (E.code.headLeaves c))) ts ∧
    ts.flatMap (Tree.support E.code.leaves) ⊆ E.code.headLeaves c

theorem requests (a : Native A D F N S) (v : F.Fin c) (t : A.stable c = true)
    (e : F.dense c = some d) (r : Read P F c d) :
    ∀ h ∈ inner P c, F.Fin h ∧ h < c ∧ R5ZHullDescent.Below F d h ∧ Domain A F d h := by
  intro h i
  rw [inner] at i
  split at i
  · contradiction
  next ts q =>
    obtain ⟨B,b,eq,k,s⟩ := r ts q
    rw [eq] at i
    obtain ⟨u,j,l⟩ := List.mem_flatMap.mp i
    exact (scan_at a b v t e le_rfl _).2.1 u ⟨k _ j,fun _ z => s (List.mem_flatMap.mpr ⟨_,j,z⟩)⟩ _ l

omit [SizeOf X] in
/-- 对任意实际机器可绕开局部比较书，只看扫描出的头和真实下标。
旧号覆盖只在有限内头上要求。 -/
theorem local_iff (a : Native A D F N S)
    (leaves : P.src.headLeaves = fun x => (F.q.support x).filterMap F.c.index)
    (old : ∀ c, F.Fin c → A.stable c = true → ∀ h ∈ inner P c, F.Fin h →
      ∀ i < fresh (P.src.headLeaves c), i ∈ P.src.headLeaves h → i ∈ P.src.headLeaves c) :
    R5ZTipDepth.Local A P F.Fin ↔ ∀ c, F.Fin c → A.stable c = true → ∀ d, F.dense c = some d →
      ∀ h ∈ inner P c, F.Fin h ∧ Short F c d (fresh (P.src.headLeaves c)) h := by
  rw [R5ZTipDescent.local_iff a.keeps a.crown a.lift]
  have k (c : X) (v : F.Fin c) (t : A.stable c = true) (d : X) (e : F.dense c = some d)
      (h : X) (i : h ∈ inner P c) (r : F.Fin h) := by
    have u := R5ZTipTails.head_width a.rules.model v leaves
    have w := R5ZTipTails.head_width a.rules.model r leaves
    exact R5ZTipRoom.compare a.rules.model v e ((u.2.2 _).mp le_rfl) r
      (fun j l p => (u.2.1 _).mp (old c v t h i r j l ((w.2.1 _).mpr p)))
  constructor
  · intro z c v t d e h i
    obtain ⟨r,l⟩ := z c v t h i
    exact ⟨r,(k c v t d e h i r).mpr l⟩
  intro z c v t h i
  obtain ⟨d,e,_⟩ := a.canonical v t
  obtain ⟨r,l⟩ := z c v t d e h i
  exact ⟨r,(k c v t d e h i r).mp l⟩

theorem local_of_reads (a : Native A D F N S)
    (r : ∀ c, F.Fin c → A.stable c = true → ∀ d, F.dense c = some d → Read P F c d) :
    R5ZTipDepth.Local A P F.Fin ∧ R5ZTipDepth.Solved A D P F.Fin := by
  have k : R5ZTipDepth.Local A P F.Fin := by
    apply (R5ZTipDescent.local_iff a.keeps a.crown a.lift).mpr
    intro c v t h i
    obtain ⟨d,e,_⟩ := a.canonical v t
    have u := requests a v t e (r c v t d e) _ i
    exact ⟨u.1,u.2.1⟩
  exact ⟨k,R5ZTipDepth.local_solved a.lift a.crown a.wf k⟩
end R5ZTipRoom
