import R5ZFrontTipRoom
import R5ZCantorLiftFrontierLocal

/-! 在成功树的实际扫描域上构造 Local。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipStruct (Tip Packet Tree Scope Pass fresh batch stage forest grows collect)
open R5ZTipOrder (Book Local All)
open R5ZTipExtend (Frames Below)
open R5ZTipDepth (scan)
open R5ZTipDescent (Prior)
open R5ZTipRoom (pass)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {h : Option X} {k : Option Z}
  {f : X → Option Z} {g : X → Option Z} {m n : ℕ} {c : X} {p : Scope X}

/-- 用户可取只含实际森林及递归子项的任意域。仅含本侧数据和目标池、数值预算。 -/
structure Bounds (A : Book X) (B : Book Z) (f : X → Option Z) (p : Scope X) (m : ℕ) : Prop where
  tail : ∀ {l x}, p.packet (.mk l x) → R5ZTipTails.Tail A.N x
  tree : ∀ {t l}, p.tree (.mk t l) → p.tip t ∧ p.packet l
  kids : ∀ {ts x}, p.packet (.mk ts x) → All p.tree ts
  fees : ∀ {i v w}, p.tip (.odd i v w) → ∀ r ∈ v, p.packet r.2
  high : ∀ {i v w}, p.tip (.odd i v w) → All p.tree w
  atom : ∀ {j x w}, p.tip (.even j x w) → All p.tip (collect w)
  src : ∀ {j x w}, p.tip (.even j x w) → A.Admits m x w
  pool : ∀ {j x w}, p.tip (.even j x w) → ∀ {u as log bs z n},
    A.code.compressTip m j x w = some (u,as) →
    batch (stage A.code B.code (pass A B f) m n).convertTip as = some (log,bs) →
    f u = some z → bs ⊆ B.pool
  cost : ∀ {j x w}, p.tip (.even j x w) → ∀ {u as log bs z y t n},
    A.code.compressTip m j x w = some (u,as) →
    batch (stage A.code B.code (pass A B f) m n).convertTip as = some (log,bs) →
    f u = some z → B.code.expandTip m j z bs = some (y,t) →
    R5ZTipCompress.demand B.C (B.side.F.values z) ≤ B.fuel ∧
      (B.Ordered bs → sizeOf t < B.fuel)

/-- 已成功的实际预算给出此谓词。子项只需把阈值以上的扫描代入父项的下一层。 -/
def Later (F : Face X) (c : X) (l : ℕ → List X) := ∃ n, ∀ r ≥ n, All (Prior F c) (l r)

noncomputable def scope (A : Book X) (F : Face X) (c : X) (p : Scope X) (m : ℕ) : Scope X where
  tip t := p.tip t ∧ Later F c (fun n => (scan A.code m n).tip t)
  tree t := p.tree t ∧ Later F c (fun n => (scan A.code m n).tree t)
  packet t := p.packet t ∧ Later F c (fun n => (scan A.code m n).packet t)
  entry := Prior F c
  less := R5ZTipOrder.tips A.side

omit [SizeOf X] in
theorem Later.sub {l s : ℕ → List X} (i : Later F c l) (j : ∀ r, s r ⊆ l (r+1)) :
    Later F c s := by
  obtain ⟨n,b⟩ := i
  exact ⟨n,fun r ge _ e => b (r+1) (by omega) _ (j r e)⟩

theorem Bounds.even (b : Bounds A B g p m) {j x w u as}
    (v : (scope A F c p m).tip (.even j x w)) (e : A.code.compressTip m j x w = some (u,as)) :
    Prior F c u ∧ All (scope A F c p m).tip (collect w) := by
  obtain ⟨uu,aa,q,_⟩ := Book.packed (b.src v.1) j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (q.read.symm.trans e))
  have eq (r : ℕ) : (scan A.code m (r+1)).tip (.even j x w) =
      aa.flatMap (scan A.code m r).tip ++ [uu] := by
    change (R5ZTipDepth.next A.code m (scan A.code m r)).tip _ = _
    simp only [R5ZTipDepth.next,e]
  constructor
  · obtain ⟨n,a⟩ := v.2
    exact a (n+1) (by omega) _ (by dsimp only;rw [eq];exact List.mem_append_right _ List.mem_cons_self)
  intro t i
  refine ⟨b.atom v.1 _ i,v.2.sub ?_⟩
  intro r y l
  rw [eq]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,(q.cover _).mpr i,l⟩)

/-- g 可取极限本身或有限预算程序。其成功只须在原号内头处与 f 一致。 -/
theorem order_local (a : Frames A F) (b : Frames B D) (v : Parent F h c)
    (width : fresh (A.code.headLeaves c) ≤ m)
    (seg : Segment F D (J F h) (J D k) f) (nat : NaturalOn F A.N D B.N (J F h) f)
    (r : Bounds A B g p m) (ok : ∀ u, Prior F c u → ∀ z, g u = some z → f u = some z) :
    Local A B (Below (J F h) f) (pass A B g) (scope A F c p m) m where
  small := rfl
  tail i := r.tail i.1
  tree i := ⟨⟨(r.tree i.1).1,i.2.sub (fun _ => List.subset_append_left _ _)⟩,
    ⟨(r.tree i.1).2,i.2.sub (fun _ => List.subset_append_right _ _)⟩⟩
  kids i t j := ⟨r.kids i.1 _ j,i.2.sub (fun _ _ e => List.mem_flatMap.mpr ⟨t,j,e⟩)⟩
  fees i t j := ⟨r.fees i.1 _ j,i.2.sub (fun _ _ e =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,j,e⟩))⟩
  high i t j := ⟨r.high i.1 _ j,i.2.sub (fun _ _ e =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,j,e⟩))⟩
  atom := by
    intro j x w i
    obtain ⟨_,_,q,_⟩ := Book.packed (r.src i.1) j
    exact (r.even i q.read).2
  even := by
    intro _ _ _ i _ _ _ _ _ _ _ _ read go run write
    have pool := r.pool i.1 read go run
    obtain ⟨budget,size⟩ := r.cost i.1 read go run write
    obtain ⟨real,lt⟩ := (r.even i read).1
    exact (entry a b v width seg nat (r.src i.1) read real.1 lt go run write
      (ok _ ⟨real,lt⟩ _ run) pool budget size).2

/-- 只要求成功运行所扫描到的直接入口下降。重复子调用逐一保留。 -/
theorem trees {l : List (Tree X)} {out : List (Tree Z)} {log : List (X × Z)}
    (src : All p.tree l) (run : forest A.code B.code (pass A B g) m n l = some (log,out))
    (inner : All (Prior F c) (l.flatMap (scan A.code m n).tree)) : All (scope A F c p m).tree l := by
  have eq (r : ℕ) (ge : n ≤ r) : log.map Prod.fst = l.flatMap (scan A.code m r).tree :=
    ((R5ZTipDepth.trace A.code B.code (A.C.changeSmall B.C) g g m r l).log _ _
      ((grows ge).tree.batch _ _ run)).1
  intro t i
  refine ⟨src _ i,n,?_⟩
  intro r ge u j
  refine inner _ ?_
  rw [← eq n le_rfl,eq r ge]
  exact List.mem_flatMap.mpr ⟨_,i,j⟩
end R5ZFrontTipRoom
