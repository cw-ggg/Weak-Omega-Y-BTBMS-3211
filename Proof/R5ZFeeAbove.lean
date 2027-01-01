import R5ZFeeTender
/-! 最高要求越过整组时，组顶本身是确实收到的非末件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m x : ℕ} {R : Receipts α} {P W : List (Letter α)} {D : List (Slot α)}

theorem below_low (b : A H m r) (v : A g r x) (e : H < g) : H < low g r := by
  have size := (Addr.size_eq (Table.pos b)).trans_le (Table.lt (Table.root b))
  rcases (Table.loc v).atCol with y|⟨P,n,rfl,_⟩
  · rw [low.eq_def,if_pos (Table.lt y)]
    exact Addr.lt_tip (Table.valid b) size e _
  rw [low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]
  exact Addr.lt_tip (Table.valid b) size (e.trans (Addr.tip_lt _ _ _)) _

theorem Tender.has (v : Tender R A r g P D) (s : SlotMax A (r+1) r g)
    (b : A H m r) (e : H < g) : ∃ k X, H < k ∧ X ≠ [] ∧ P = before R.toSheet A (r+1) k ++ X := by
  cases v with
  | onward =>
    rw [child_end s,List.map_append,List.map_singleton]
    exact ⟨_,[_],e,List.cons_ne_nil _ _,rfl⟩
  | zero => exact ⟨_,[_],e,List.cons_ne_nil _ _,rfl⟩
  | bare => exact ⟨_,[_],below_low b s.bit e,List.cons_ne_nil _ _,rfl⟩
  | full => exact ⟨_,_::_,below_low b s.bit e,List.cons_ne_nil _ _,rfl⟩

theorem between_front (v : A H H.q x) (z : H < h) (y : g ≤ H) :
    ∃ W, (front A x h).map Prod.fst = (front A x g).map Prod.fst ++ W ∧ H ∈ W := by
  let L := (front A x h).map Prod.fst
  have o : L.Pairwise (· < ·) := front_sorted _ _ _
  have a : L.filter (fun u => decide (u < g)) = (front A x g).map Prod.fst := by
    apply List.Pairwise.eq_of_mem_iff (o.filter _) (front_sorted _ _ _)
    intro k
    rw [List.mem_filter,row_bit,decide_eq_true_eq,row_bit]
    exact ⟨fun b => ⟨b.1.1,b.2⟩,fun b => ⟨⟨b.1,(b.2.trans_le y).trans z⟩,b.2⟩⟩
  rw [← a]
  have u : H ∈ L := row_bit.mpr ⟨v,z⟩
  suffices ∀ K : List Addr, K.Pairwise (· < ·) → H ∈ K →
      ∃ W, K = K.filter (fun k => decide (k < g)) ++ W ∧ H ∈ W from this L o u
  intro K p k
  induction K with
  | nil => contradiction
  | cons b K ih =>
    obtain ⟨s,d⟩ := List.pairwise_cons.mp p
    rw [List.filter_cons]
    split
    next e =>
      have o := of_decide_eq_true e
      obtain ⟨W,f,t⟩ := ih d ((List.mem_cons.mp k).resolve_left (fun a => y.not_gt (a.trans_lt o)))
      exact ⟨W,congrArg (b::·) f,t⟩
    next e =>
      have l := le_of_not_gt (fun v : b < g => e (decide_eq_true v))
      rw [List.filter_eq_nil_iff.mpr (fun a v => by simp [(l.trans_lt (s a v)).not_gt])]
      exact ⟨_,rfl,k⟩

omit [OrderBot α] in
theorem reduce_greater {a : Letter α} (b : a ∈ W) (z : P ≠ []) :
    [a] < reduce (W ++ P) := by
  obtain ⟨c,T,u,l⟩ := reduce_hit b
  have k : [a] ≤ reduce W := by
    rw [u];exact consLe.mpr (l.eq_or_lt.elim (fun e => .inr ⟨e,nilLe _⟩) Or.inl)
  obtain ⟨h,v⟩ := List.exists_mem_of_ne_nil _ z
  obtain ⟨_,_,e,_⟩ := reduce_hit v
  rw [reduce_split,e]
  exact k.trans_lt (by simpa only [credit_nil] using credit_strict (reduce W) (List.nil_lt_cons _ _))

theorem Tender.over (v : Tender R A r g P D) (s : SlotMax A (r+1) r g)
    (b : LastPaid A r m H) (e : H < g) (n : 0 < H.deg) :
    credit (reduce (before R.toSheet A r H)) [pureFee H.deg] < reduce P := by
  obtain ⟨k,X,y,z,u⟩ := v.has s b.paid.1 e
  have p := Table.root (Table.lower s.bit (Table.dest b.paid.1) e.le)
  obtain ⟨W,f,t⟩ := between_front p y (Addr.tip_lt H r 0).le
  rw [← front_eq R.toSheet b s.bit ((Addr.tip_lt _ _ _).trans e).le,u,before,before,f,
    List.map_append,List.append_assoc,reduce_split]
  apply credit_strict _ (reduce_greater _ z)
  exact List.mem_map.mpr ⟨_,t,if_neg n.ne'⟩
end
end R5Z.Fee
