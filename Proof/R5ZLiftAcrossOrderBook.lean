import R5ZCantorLiftLocal
/-! 共同册的两段精确传送，及有限标签的保序重编号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZLiftAcrossOrder
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Named (Books Rising)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b c B : Books α α} {e a E : Books β β} {w v : List α} {u t : List β}

theorem ordered (xs : List α) : (xs.insertionSort (· ≤ ·)).dedup.Pairwise (· < ·) := by
  let l := xs.insertionSort (· ≤ ·)
  have h : l.dedup.Pairwise (· ≤ ·) := (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist l)
  exact List.Pairwise.imp₂ (fun _ _ p q => lt_of_le_of_ne p q) h (List.nodup_dedup l)

theorem merge {xs zs : List α} {ys rs : List β}
    (l : xs.mapM f = some ys) (r : zs.mapM f = some rs) (h : Rising f (xs ++ zs)) :
    ((xs ++ zs).insertionSort (· ≤ ·)).dedup.mapM f =
      some ((ys ++ rs).insertionSort (· ≤ ·)).dedup := by
  let s := ((xs ++ zs).insertionSort (· ≤ ·)).dedup
  have m : ∀ x, x ∈ s ↔ x ∈ xs ++ zs := by simp [s]
  have k : Rising f s := fun _ i _ j => h _ ((m _).mp i) _ ((m _).mp j)
  have p : (xs ++ zs).mapM f = some (ys ++ rs) := by
    rw [List.mapM_append,l,r]; rfl
  obtain ⟨vs,d⟩ := (Table.map_all (xs:=s) (f:=f)).mpr
    (fun _ i => (Table.map_all.mp ⟨_,p⟩) _ ((m _).mp i))
  have eq : vs = ((ys ++ rs).insertionSort (· ≤ ·)).dedup := by
    apply (k.target (ordered _) (Table.map_iff.mp d)).eq_of_mem_iff (ordered _)
    intro y
    rw [mem_image d,List.mem_dedup,List.mem_insertionSort,mem_image p]
    simp only [m]
  exact d.trans (congrArg some eq)

theorem union_map (h : Align A D F G N M S T P Q f)
    (l : Piece A F N S P b w) (r : Piece A F N S P c v)
    (i : A.transfer D f b w = some (e,u)) (j : A.transfer D f c v = some (a,t)) :
    (unionBook b c).old.mapM (F.c.moveSmall G.c) = some (unionBook e a).old ∧
    (unionBook b c).high.mapM f = some (unionBook e a).high := by
  obtain ⟨o,p,_⟩ := transfer_iff.mp i
  obtain ⟨s,q,_⟩ := transfer_iff.mp j
  rw [h.left.codec,h.right.codec] at o s
  refine ⟨merge o s ?_,merge p q ?_⟩
  · have tags : Tagged F.c (b.old ++ c.old) := List.forall_mem_append.mpr ⟨l.low,r.low⟩
    intro x m y n z d g k w'
    obtain ⟨_,rfl⟩ := tags x m
    obtain ⟨_,rfl⟩ := tags y n
    rw [h.left.model.ready.toCorrect.move_tag] at k w'
    rw [← Option.some.inj k,← Option.some.inj w']
    exact h.right.model.ready.tag_order (h.left.model.ready.tag_order.lt_iff_lt.mp z)
  have prior : ∀ x ∈ b.high ++ c.high, P x := List.forall_mem_append.mpr
    ⟨fun _ m => l.prior _ (.inl m),fun _ m => r.prior _ (.inl m)⟩
  exact fun x m y n => h.seg.lt x (prior _ m) y (prior _ n)

theorem embed {xs ys : List α} (s : xs ⊆ ys) {i : ℕ} (p : i < xs.length) :
    ∃ j < ys.length, xs[i]?.bind (Table.number ys) = some j := by
  have m := s (List.getElem_mem p)
  exact ⟨_,List.idxOf_lt_length_of_mem m,by rw [List.getElem?_eq_getElem p,Option.bind_some,
    Table.number,if_pos m]⟩

theorem embed_lt {xs ys : List α} (p : xs.Pairwise (· < ·)) (q : ys.Pairwise (· < ·))
    {i j u v : ℕ} (k : i < j) (l : xs[i]?.bind (Table.number ys) = some u)
    (r : xs[j]?.bind (Table.number ys) = some v) : u < v := by
  obtain ⟨_,m,g⟩ := Option.bind_eq_some_iff.mp l
  obtain ⟨_,n,d⟩ := Option.bind_eq_some_iff.mp r
  exact (Table.lookup_lt q ((Table.lookup q).mp g) ((Table.lookup q).mp d)).mpr
    ((Table.lookup_lt p m n).mp k)

theorem slot_total (o : b.old ⊆ B.old) (p : b.high ⊆ B.high) {i : ℕ}
    (m : i < b.old.length + b.high.length) : ∃ j, slot b B i = some j := by
  unfold slot
  split
  · next h => obtain ⟨_,_,k⟩ := embed o h; exact ⟨_,k⟩
  next h =>
    obtain ⟨j,_,k⟩ := embed p (i:=i-b.old.length) (by omega)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,k,rfl⟩⟩

theorem slot_lt (p : b.old.Pairwise (· < ·)) (q : b.high.Pairwise (· < ·))
    (r : B.old.Pairwise (· < ·)) (s : B.high.Pairwise (· < ·)) {i j x y : ℕ}
    (k : i < j) (l : slot b B i = some x) (m : slot b B j = some y) : x < y := by
  unfold slot at l m
  split at l <;> split at m
  · exact embed_lt p r k l m
  · obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp m
    have t := (List.getElem?_eq_some_iff.mp ((Table.lookup r).mp g)).choose
    omega
  · omega
  obtain ⟨_,a',rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨_,b',rfl⟩ := Option.map_eq_some_iff.mp m
  exact Nat.add_lt_add_left (embed_lt q s (by omega) a' b') _

theorem reprice_on {xs : List α} (h : F.Model N) (p : b.old.Pairwise (· < ·))
    (q : b.high.Pairwise (· < ·)) (r : B.old.Pairwise (· < ·)) (s : B.high.Pairwise (· < ·))
    (o : b.old ⊆ B.old) (a' : b.high ⊆ B.high)
    (m : ∀ z ∈ xs, ∃ i < b.old.length + b.high.length, z = F.c.tag i) :
    On N N (reprice F b B) xs := by
  constructor
  · intro z n
    obtain ⟨i,k,rfl⟩ := m _ n
    obtain ⟨j,g⟩ := slot_total o a' k
    refine ⟨?_,F.c.tag j,?_,?_⟩
    · rw [Fixed,h.ready.tag,Small.epsilon]
    · unfold reprice
      rw [h.ready.index,Option.bind_some,g,Option.map_some]
    rw [Fixed,h.ready.tag,Small.epsilon]
  intro x n y l k u' v' d g
  obtain ⟨i,_,rfl⟩ := m _ n
  obtain ⟨j,_,rfl⟩ := m _ l
  rw [h.ready.tag,h.ready.tag,Small.increase.lt_iff_lt] at k
  unfold reprice at d g
  rw [h.ready.index,Option.bind_some] at d g
  obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp d
  obtain ⟨_,c',rfl⟩ := Option.map_eq_some_iff.mp g
  rw [h.ready.tag,h.ready.tag]
  exact Small.increase (slot_lt p q r s k a c')

theorem embed_same {xs zs : List α} {ys rs : List β}
    (l : xs.mapM f = some ys) (r : zs.mapM f = some rs) (q : zs.Pairwise (· < ·))
    (s : rs.Pairwise (· < ·)) {i j : ℕ} (m : xs[i]?.bind (Table.number zs) = some j) :
    ys[i]?.bind (Table.number rs) = some j := by
  obtain ⟨x,g,n⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨y,k,p⟩ := Table.column (Table.map_iff.mp l) g
  obtain ⟨z,d,t'⟩ := Table.column (Table.map_iff.mp r) ((Table.lookup q).mp n)
  obtain rfl := Option.some.inj (p.symm.trans t')
  exact Option.bind_eq_some_iff.mpr ⟨_,k,(Table.lookup s).mpr d⟩

theorem slot_same {g : α → Option β}
    (o : b.old.mapM g = some e.old) (p : b.high.mapM f = some e.high)
    (s : B.old.mapM g = some E.old) (q : B.high.mapM f = some E.high)
    (l : B.old.Pairwise (· < ·)) (r : B.high.Pairwise (· < ·))
    (l' : E.old.Pairwise (· < ·)) (r' : E.high.Pairwise (· < ·))
    {i j : ℕ} (m : slot b B i = some j) : slot e E i = some j := by
  unfold slot at m ⊢
  rw [← (Table.map_iff.mp o).length_eq,← (Table.map_iff.mp s).length_eq]
  split at m
  · next k => rw [if_pos k]; exact embed_same o s l l' m
  next k =>
    rw [if_neg k]
    obtain ⟨_,d,rfl⟩ := Option.map_eq_some_iff.mp m
    rw [embed_same p q r r' d,Option.map_some]

end R5ZLiftAcrossOrder
