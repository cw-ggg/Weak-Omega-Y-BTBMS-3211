import R5ZFeeMixedVisible
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
variable {α : Type} [LinearOrder α] {P T : List (Token α)}

theorem scan_front (d : Desc ((P ++ T).map fun a => (ofLex a).1)) :
    Physical.scan (reduce (P.map Physical.cost)) [] (reduce (P ++ T)) = reduce T := by
  induction P with
  | nil =>
    rw [List.nil_append,List.map_nil,reduce]
    cases reduce T with
    | nil => rfl
    | cons a U => rw [Physical.scan,if_neg (credit_pos [] (Physical.cost a)).not_ge]
  | cons a P ih =>
    obtain ⟨⟨m,u⟩,rfl⟩ := toLex.surjective a
    rw [List.cons_append,List.map_cons] at d
    have v : ∀ t ∈ reduce (P ++ T), (ofLex t).1 ≤ m := fun t k => d.le (List.mem_map_of_mem (reduced_mem k))
    rw [List.cons_append,List.map_cons,reduce,reduce]
    exact (scan_one (W:=reduce (P.map Physical.cost)) v u).trans (ih d.tail)

variable [OrderBot α] {M : Sheet α} {R : Receipts α}

/-- 落点晚父新增的每个地址，后面有一笔严格更贵的晚父行。 -/
def Absorbed (M : Sheet α) (A : Table) (q x : ℕ) (H : Addr) : Prop :=
  ∀ a ∈ newRows A q x H, q ≤ a.1.q → ∃ c ∈ newRows A q x H,
    Asc a c ∧ chargedRow M A x a.1 < chargedRow M A x c.1

theorem original_rows (t : A.Return q x) (H : Addr) :
    ((newRows A q x H).filter fun a => decide (a.1.q < q)).map Prod.fst =
      (keptRows A q x H).map Prod.fst := by
  have u : (newRows A q x H).Pairwise Asc := ((rows_asc _ _).filter _).filter _
  have w : (keptRows A q x H).Pairwise Asc := ((rows_asc _ _).filter _).filter _
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·)) (List.pairwise_map.mpr (u.filter _)) (List.pairwise_map.mpr w)
  intro h
  constructor
  · intro y
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp y
    obtain ⟨b,c⟩ := List.mem_filter.mp k
    obtain ⟨e,l⟩ := List.mem_filter.mp b
    obtain ⟨p,z⟩ := at_front.mp e
    have old := (t (of_decide_eq_true c)).mpr (Table.root p.1)
    obtain ⟨i,_,v,f⟩ := last_on (P:=col A q a.1) ⟨_,Table.lt old,old⟩
    exact List.mem_map.mpr ⟨(a.1,i),List.mem_filter.mpr ⟨at_front.mpr ⟨⟨v,
      fun ⦃_⦄ k => f _ (Table.lt k) k⟩,z⟩,decide_eq_true fun h => (lt_irrefl a.1)
      (h (of_decide_eq_true l) p.1)⟩,rfl⟩
  intro y
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp ((addresses t H).subset y)
  obtain ⟨b,e,r⟩ := List.mem_map.mp y
  have l := Table.lt (Table.root (at_front.mp (List.mem_filter.mp e).1).1.1)
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨k,decide_eq_true (r ▸ l)⟩,rfl⟩

theorem cost_eq (t : A.Return q x) (w : Inside A q x) (u : Absorbed M A q x H) :
    amount (Fee.later q (ledger M A x H)) = reduce ((markedRows M A q (keptRows A q x H)).map Physical.cost) := by
  have y : (newRows A q x H).Pairwise Asc := ((rows_asc _ _).filter _).filter _
  have k := filter_reduce y (fun a => [chargedRow M A x a.1]) (fun a => decide (a.1.q < q)) (by
    intro a l n b v
    obtain rfl := List.mem_singleton.mp v
    obtain ⟨c,e,p,h⟩ := u _ l (le_of_not_gt fun z => n (decide_eq_true z))
    exact ⟨_,e,p,_,List.mem_singleton_self _,h⟩)
  have flat (L : List Row) : L.flatMap (fun a => [chargedRow M A x a.1]) =
      (L.map Prod.fst).map (chargedRow M A x) := by
    induction L with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons,ih];rfl
  rw [flat,flat,original_rows t] at k
  rw [ledger,later_reduce (front_order _ _ _ _),Fee.later,forget_tags ((front_order M A x H).sublist
    (List.filter_sublist.map _)),frontSlots,List.filter_map]
  suffices reduce (((newRows A q x H).map Prod.fst).map (chargedRow M A x)) =
      reduce (((keptRows A q x H).map Prod.fst).map (chargedRow M A q)) by
    simp only [List.map_map,markedRows] at this ⊢
    exact this
  rw [k]
  apply congrArg reduce
  apply List.map_congr_left
  intro h e
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp e
  have l := Table.lt (Table.root (at_front.mp (List.mem_filter.mp k).1).1.1)
  simp only [chargedRow,Sheet.nominal,M.old_eq l w]

theorem rest (t : A.Return q x) (w : Inside A q x) (u : Absorbed M A q x H) :
    Physical.scan (amount (Fee.later q (ledger M A x H))) [] (ledger M A q H) = earlier q (ledger M A x H) := by
  have d := front_order M A q H
  rw [old_parts t w] at d
  rw [cost_eq t w u,ledger,old_parts t w,scan_front d,ledger,earlier_reduce (front_order _ _ _ _)]

/-- 将旧根的扫描结果和落点的实余串分别拆成同一前账及各自的末费。 -/
theorem balance (t : A.Return q x) (w : Inside A q x) (u : Absorbed R.toSheet A q x H)
    (l : LastPaid A q m H) (p : LastPaid A x m H) {a : Letter α} {D : List (Slot α)}
    (f : R.final A q m H = mark m a :: D) (k : ∀ s ∈ R.final A x m H, (ofLex s).1 < q) :
    face R A q x < credit (reduce (before R.toSheet A q H)) [a] ∧
    ∃ P, Physical.scan (face R A q x) [] (total R A q) = credit P (R.final A q m H) ∧
      tailAt R A q x = credit P (R.final A x m H) := by
  have ds : Desc (ledger R.toSheet A x H) := reduce_desc _
  have z : face R A q x = amount (Fee.later q (ledger R.toSheet A x H)) := by
    rw [face,all_pay R p,later_credit ds k]
  have y : amount (Fee.later q (ledger R.toSheet A x H)) ≤ amount (ledger R.toSheet A q H) := by
    rw [cost_eq t w u,ledger,forget_tags (front_order _ _ _ _),old_parts t w,List.map_append,reduce_split]
    exact (credit_nil _).symm.le.trans ((credit_strict _).monotone (nilLe _))
  have b := y.trans_lt (credit_pos _ a)
  refine ⟨by rw [z,←front_amount];exact b, earlier q (ledger R.toSheet A x H),?_,?_⟩
  · have w0 := scan_short (P:=ledger R.toSheet A q H) (reduce_desc _) (front_parent _ l)
      (show Desc ([] : List (Letter α)) from .nil) b D
    rw [all_pay R l,f,z,show mark m a = tag m a from rfl,w0,rest t w u]
  rw [tailAt,all_pay R p,earlier_credit ds k]

theorem query (t : A.Return q x) (w : Inside A q x) (u : Absorbed R.toSheet A q x H)
    (l : LastPaid A q m H) (p : LastPaid A x m H) {a : Letter α} {D : List (Slot α)}
    (f : R.final A q m H = mark m a :: D) (e : R.final A q m H = R.final A x m H)
    (k : ∀ s ∈ mark m a :: D, (ofLex s).1 < q) :
    face R A q x < credit (reduce (before R.toSheet A q H)) [a] ∧
    tailAt R A q x = Physical.scan (face R A q x) [] (total R A q) := by
  obtain ⟨h,P,left,right⟩ := balance t w u l p f (by rw [←e,f];exact k)
  exact ⟨h,by rw [left,right,e]⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
