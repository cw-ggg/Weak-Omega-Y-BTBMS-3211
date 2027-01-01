import R5ZStableCrownBTFees
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
variable {path extra : List ℕ} {r : Charges} {i j n u : ℕ} {b Y U : Column}
  {ts us hs ls : List BTree}

def Lower (j : ℕ) (ts : List BTree) : Prop :=
  ∀ t ∈ ts, ∀ tip low, t = .mk tip low → tip.k ≤ 2*j+1

/-- 非空实付，任意多同胞，附件取纯价或空价。低孩子的名次全部能截回 active。 -/
inductive Reads : ℕ → ℕ → List ℕ → Stack → List BTree → Prop where
  | nil {z u : ℕ} {path : List ℕ} : Reads z u path [] []
  | node {z u p j : ℕ} {path : List ℕ} {c Y : Column} {T B S : Stack} {r : Charges}
      {hs ls us : List BTree} :
      Pad u c p Y → Noninc (tokens (priceRow z c)) → p ∈ path → j = path.idxOf p →
      List.Forall₂ (ReadFee z (path.take (j+1))) Y r →
      B = (PhysBT.body z T).cols → T = B ++ S →
      Reads (z+1) z (path.take (j+1) ++ [z]) B (hs ++ ls) → Higher j hs → Lower j ls →
      Reads (z+1+B.length) u path S us →
      Reads z u path (c::T) (.mk (.odd j r hs) (.mk ls Tree.empty)::us)

/-- 真实 put 的两次递归使用不同祖先表。低孩子只见 active，仍以 z 作首父。 -/
inductive Writes : ℕ → ℕ → List ℕ → List BTree → Stack → Prop where
  | nil {z u : ℕ} {path : List ℕ} : Writes z u path [] []
  | node {z u p j : ℕ} {path : List ℕ} {c : Column} {H L S : Stack} {r : Charges}
      {hs ls us : List BTree} :
      path[j]? = some p → PutFees z (path.take (j+1)) [(u,Tree.empty),(p,Tree.empty)] r c →
      Writes (z+1) z (path.take (j+1) ++ [z]) hs H →
      Writes (z+1+H.length) z (path.take (j+1)) ls L →
      Writes (z+1+(H ++ L).length) u path us S →
      Writes z u path (.mk (.odd j r hs) (.mk ls Tree.empty)::us) (c::((H ++ L) ++ S))

theorem Writes.split (a : Writes z u path (hs ++ ls) R) :
    ∃ H L, R = H ++ L ∧ Writes z u path hs H ∧ Writes (z+H.length) u path ls L := by
  induction hs generalizing z R with
  | nil => exact ⟨[],R,rfl,.nil,a⟩
  | cons t ts ih =>
    rw [List.cons_append] at a
    cases a with
    | @node z u p j path c H L S _ _ _ _ get pay hi lo rest =>
      obtain ⟨Y,Z,rfl,y,b⟩ := ih rest
      refine ⟨_,Z,?_,.node get pay hi lo y,?_⟩
      · simp
      rw [show z+(c::((H ++ L) ++ Y)).length=z+1+(H ++ L).length+Y.length by simp;omega]
      exact b

theorem Writes.shorten (a : Writes z u (path ++ extra) ts R) (len : j < path.length)
    (lo : Lower j ts) : Writes z u path ts R := by
  induction ts generalizing z R with
  | nil => cases a;exact .nil
  | cons t ts ih =>
    cases a with
    | @node z _ p i _ c H L S r hs ls us get pay hi low rest =>
      have small : 2*i+1 ≤ 2*j+1 := lo _ List.mem_cons_self _ _ rfl
      have le : i < path.length := by omega
      rw [List.getElem?_append_left le] at get
      rw [List.take_append_of_le_length le] at pay hi low
      exact .node get pay hi low (ih rest (fun t m => lo _ (List.mem_cons_of_mem _ m)))

theorem Reads.write (a : Reads z u path R ts) : Writes z u path ts R := by
  induction a with
  | nil => exact .nil
  | @node z u p j path c Y T B S r hs ls us pad ord mem idx pay _ eq _ _ low _ down tail =>
    have len : j < path.length := idx ▸ List.idxOf_lt_length_iff.mpr mem
    obtain ⟨H,L,rfl,hi,lo⟩ := down.split
    subst T
    exact .node (by rw [idx];exact List.getElem?_idxOf mem) (pad.put ord pay) hi
      (lo.shorten (by simp;omega) low) tail

theorem Writes.unique (a : Writes z u path ts R) (b : Writes z u path ts T) : R = T := by
  induction a generalizing T with
  | nil => cases b;rfl
  | node get pay _ _ _ hi lo rest =>
    cases b with
    | node get' pay' h l s =>
      obtain rfl := Option.some.inj (get.symm.trans get')
      obtain rfl := pay.unique pay'
      obtain rfl := hi h
      obtain rfl := lo l
      rw [rest s]

theorem split_unique (a : Higher j hs) (b : Lower j ls) (c : Higher j ts) (d : Lower j us)
    (e : hs ++ ls = ts ++ us) : hs = ts ∧ ls = us := by
  rcases List.append_eq_append_iff.mp e with ⟨T,rfl,t⟩|⟨T,rfl,t⟩
  · cases T with
    | nil => simpa using t
    | cons v T =>
      obtain ⟨tip,low⟩ := v
      have k := c _ (List.mem_append.mpr (.inr List.mem_cons_self)) _ _ rfl
      rw [t] at b;exact (k.not_ge (b _ List.mem_cons_self _ _ rfl)).elim
  cases T with
  | nil => simp [t]
  | cons v T =>
    obtain ⟨tip,low⟩ := v
    have k := a _ (List.mem_append.mpr (.inr List.mem_cons_self)) _ _ rfl
    rw [t] at d;exact (k.not_ge (d _ List.mem_cons_self _ _ rfl)).elim

theorem Reads.unique (a : Reads z u path R ts) (b : Reads z u path R us) : ts = us := by
  induction a generalizing us with
  | nil => cases b;rfl
  | node pad _ _ idx pay body layout _ hi lo _ down tail =>
    cases b with
    | node pad' _ _ idx' pay' body' layout' sub h l s =>
      obtain ⟨rfl,rfl⟩ := pad.unique pad'
      obtain rfl := idx.trans idx'.symm
      obtain rfl := read_fees_unique pay pay'
      obtain rfl := body.trans body'.symm
      obtain rfl := List.append_cancel_left (layout.symm.trans layout')
      obtain ⟨rfl,rfl⟩ := split_unique hi lo h l (down sub)
      rw [tail s]

def ReadBT (D : Forest) (ts : List BTree) : Prop := D.cols.head? = some [] ∧
  Reads 1 0 [0] D.cols.tail ts ∧ ∀ t ∈ ts, ∀ tip low, t = .mk tip low → tip.k = 1

def WriteBT (ts : List BTree) (D : Forest) : Prop := D.cols.head? = some [] ∧
  Writes 1 0 [0] ts D.cols.tail

theorem read_write (h : ReadBT D ts) : ∀ J, WriteBT ts J ↔ J = D := by
  intro J
  constructor
  · intro g
    apply cols_inj
    obtain ⟨R,e⟩ := List.head?_eq_some_iff.mp h.1
    obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp g.1
    have r := g.2.unique h.2.1.write
    rw [t,e,List.tail_cons,List.tail_cons] at r
    rw [t,e,r]
  rintro rfl;exact ⟨h.1,h.2.1.write⟩

end R5ZStableCrownBT
