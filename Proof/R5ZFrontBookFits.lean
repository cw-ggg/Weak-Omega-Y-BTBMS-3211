import R5ZFrontBookTrace

/-! 固定深度与原端口键相符时的 Fits。只核查实际表的计数与查找。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontBook
open R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipOrder (Book All Valid key)
open R5ZTipStruct (Tip)
open R5ZTipCompress (Separate fetch)
open R5ZTipDepth (Machine)
open R5ZFrontTipRoom (Fits Keys)
open Frontier (Trees)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ}
  {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {Q : Machine Z X}
  {x u : X} {y : Z} {l t : Trees X} {s r : Trees Z} {pool : List (Tip X)}

def Counts (A : Book X) (a : Tip X → ℕ) (pool : List (Tip X)) :=
  ∀ t ∈ pool, (pool.filter (fun u => decide (a u < a t))).length = key A.side pool t

theorem counts (good : All (Valid A.side).tip pool) : Sorted A.side a pool ↔ Counts A a pool := by
  let I : Stock A := ⟨pool,good,0⟩
  constructor
  · intro h t i
    unfold key R5ZTipCompress.rank
    congr 1
    apply List.filter_congr
    intro u j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,R5ZTipOrder.lt_iff]
    refine ⟨fun r => ?_,h _ j _ i⟩
    rcases A.native.sound.lines.tip.tri (good _ j) (good _ i) with g|rfl|g
    · exact g
    · exact (lt_irrefl _ r).elim
    exact (r.not_gt (h _ i _ j g)).elim
  intro h x i y j r
  have p : key A.side pool x < key A.side pool y := R5ZFrontTipRoom.cost I.book x i y j r
  rw [← h x i,← h y j] at p
  by_contra! z
  exact p.not_ge (R5ZTipCompress.filters _ _ _ (fun _ _ e =>
    decide_eq_true ((of_decide_eq_true e).trans_le z))).1

omit [LinearOrder X] [SizeOf X] in
theorem fetches : Separate a pool ↔ ∀ t ∈ pool, fetch a pool (a t) = some t := by
  refine ⟨fun h _ i => R5ZTipCompress.fetch_mem h i,?_⟩
  intro h x i y j e
  exact Option.some.inj ((h x i).symm.trans (by rw [e,h y j]))

def Audit (A : Book X) (a : Tip X → ℕ) (b : Tip Z → ℕ) (e : Row X × Row Z) :=
  Counts A a e.1.1 ∧ ∀ t ∈ e.2.1, fetch b e.2.1 (b t) = some t

theorem Evidence.audit (e : Evidence A B a b R S P x l r) :
    Checked A B a b R S P x l ↔ All (Audit A a b) (ledger A B a b R S P x l) := by
  unfold Checked All
  exact forall_congr' fun _ => forall_congr' fun i => and_congr (counts (e.good _ i).1) fetches

def union (l : Items X Z) := l.flatMap (fun e => e.1.1)

def Within (A : Book X) (l : Items X Z) := All (fun e => e.1.2 ≤ A.fuel) l

theorem fixed {w : Items X Z} (g : All (Good A B) w) (d : Within A w)
    (h : Counts A a (union w)) :
    ∃ I : Stock A, I.fuel = A.fuel ∧ Keys I.book a ∧ ∀ e ∈ w, I.Holds e.1 := by
  have v : All (Valid A.side).tip (union w) := by
    intro x i
    obtain ⟨_,j,k⟩ := List.mem_flatMap.mp i
    exact (g _ j).1 _ k
  exact ⟨⟨_,v,A.fuel⟩,rfl,(counts v).mpr h,fun _ j => ⟨fun _ k => List.mem_flatMap.mpr ⟨_,j,k⟩,d _ j⟩⟩

theorem transpose {w : Items X Z} (g : All (Good A B) w) :
    All (Good B A) (w.map Prod.swap) := by
  intro _ i;obtain ⟨_,j,rfl⟩ := List.mem_map.mp i;exact (g _ j).symm

/-- 两张相反方向的账合并后，逐号统计两侧的前项数。 -/
theorem fitsMixed (e : Evidence A B a b R S P x l r) (d : Evidence B A b a S R Q y s t)
    : let i := ledger A B a b R S P x l
      let j := ledger B A b a S R Q y s
      Within A (i ++ j.map Prod.swap) → Within B (j ++ i.map Prod.swap) →
      Counts A a (union (i ++ j.map Prod.swap)) → Counts B b (union (j ++ i.map Prod.swap)) →
      ∃ (I : Stock A) (K : Stock B), Fits I.book K.book R S P x l ∧ Fits K.book I.book S R Q y s := by
  intro i j left right ka kb
  obtain ⟨I,u,h,p⟩ := fixed (List.forall_mem_append.mpr ⟨e.good,transpose d.good⟩) left ka
  obtain ⟨K,v,k,q⟩ := fixed (List.forall_mem_append.mpr ⟨d.good,transpose e.good⟩) right kb
  exact ⟨I,K,e.fits (fun _ z => ⟨p _ (List.mem_append_left _ z),
      q _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.swap) z))⟩) u v h k.separate,
    d.fits (fun _ z => ⟨q _ (List.mem_append_left _ z),
      p _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.swap) z))⟩) v u k h.separate⟩

/-- 同向的目标端只需逐一取回。 -/
theorem fitsSame (e : Evidence A B a b R S P x l r) (d : Evidence A B a b R S P u t s) :
    let w := ledger A B a b R S P x l ++ ledger A B a b R S P u t
    let ys := union (w.map Prod.swap)
    Within A w → Within B (w.map Prod.swap) → Counts A a (union w) →
    (∀ t ∈ ys, fetch b ys (b t) = some t) →
    ∃ (I : Stock A) (K : Stock B), Fits I.book K.book R S P x l ∧ Fits I.book K.book R S P u t := by
  intro w ys left right ka kb
  have g : All (Good A B) w := List.forall_mem_append.mpr ⟨e.good,d.good⟩
  obtain ⟨I,p,h,v⟩ := fixed g left ka
  have z : All (Valid B.side).tip ys := by
    intro _ i;obtain ⟨_,j,k⟩ := List.mem_flatMap.mp i;exact (transpose g _ j).1 _ k
  let K : Stock B := ⟨ys,z,B.fuel⟩
  have all : All (Stock.Has I K) w := by
    intro _ i
    have k := List.mem_map_of_mem (f:=Prod.swap) i
    exact ⟨v _ i,fun _ j => List.mem_flatMap.mpr ⟨_,k,j⟩,right _ k⟩
  obtain ⟨l',r'⟩ := List.forall_mem_append.mp all
  exact ⟨I,K,e.fits l' p rfl h (fetches.mpr kb),d.fits r' p rfl h (fetches.mpr kb)⟩
/-- 原机只用名次作键时的精确条件。只查来源中同一低区内的同名次项。 -/
theorem Evidence.byGrade (e : Evidence A B Tip.k Tip.k R S P x l r) :
    Checked A B Tip.k Tip.k R S P x l ↔
      ∀ i ∈ ledger A B Tip.k Tip.k R S P x l, Separate Tip.k i.1.1 := by
  constructor
  · exact fun h _ i => (sorted_iff (A:=A) (e.good _ i).1).mp (h _ i).1
  exact fun h _ i => ⟨(sorted_iff (A:=A) (e.good _ i).1).mpr (h _ i),
    R5ZTipCompress.separate_sorted (e.grades rfl _ i)⟩
end R5ZFrontBook
