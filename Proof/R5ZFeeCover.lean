import R5ZFeePayMore
/-! 旧根被晚父接走的每一地址都在真实新前账上，仍按旧名开价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {q z m x : ℕ} {H g h : Addr} {M : Sheet α}

def keptRows (A : Table) (q z : ℕ) (H : Addr) :=
  (front A q H).filter fun r => decide (¬ uncovered A q z r.1)

def newRows (A : Table) (q z : ℕ) (H : Addr) :=
  (front A z H).filter fun r => decide (q ≤ r.2)

def markedRows (M : Sheet α) (A : Table) (x : ℕ) (L : List Row) :=
  L.map fun a => mark a.2 (chargedRow M A x a.1)

theorem old_parts (a : A.Return q z) (b : Inside A q z) (M : Sheet α) (H : Addr) :
    frontSlots M A q H = markedRows M A q (keptRows A q z H) ++ earlier q (frontSlots M A z H) := by
  let L := front A q H
  let p : Row → Bool := fun a => decide (uncovered A q z a.1)
  have u := show L.Pairwise Asc from (rows_asc A q).filter _
  have e : L = L.filter (fun r => !p r) ++ L.filter p := by
    letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
    letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
    apply u.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨u.filter _,u.filter _,?_⟩
      intro i t j v
      have y := (List.mem_filter.mp t).2
      have k := (List.mem_filter.mp v).2
      simp [p] at y k
      exact lt_of_not_ge fun s => y (fun ⦃_ _⦄ u z => (k u z).trans_le s)
    intro r
    simp only [List.mem_append,List.mem_filter]
    cases p r <;> simp
  have y : L.filter (fun r => !p r) = keptRows A q z H := by simp [L,p,keptRows,decide_not]
  have w : L.filter p = (front A z H).filter (fun a => decide (a.2 < q)) := (rows_back a H).symm
  change markedRows M A q L = _
  rw [e,y,w,markedRows,List.map_append,earlier,frontSlots,List.filter_map]
  apply congrArg (_ ++ ·)
  apply List.map_congr_left
  intro i t
  obtain ⟨v,l⟩ := List.mem_filter.mp t
  have u := (Table.le (at_front.mp v).1.1).trans_lt (of_decide_eq_true l)
  unfold chargedRow Sheet.nominal
  rw [M.old_eq u b]

theorem addresses (a : A.Return q z) (H : Addr) :
    ((keptRows A q z H).map Prod.fst).Sublist ((newRows A q z H).map Prod.fst) := by
  apply asc_sub
  · exact (((rows_asc A q).filter _).filter _).map _ fun _ _ t => t
  · exact (((rows_asc A z).filter _).filter _).map _ fun _ _ t => t
  intro g v
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp v
  obtain ⟨b,w⟩ := List.mem_filter.mp t
  obtain ⟨u,h⟩ := at_front.mp b
  have y := (a (Table.lt u.1)).mp u.1
  obtain ⟨j,_,r,m⟩ := last_on (P:=col A z i.1) ⟨_,Table.lt y,y⟩
  have p : Pays (col A z) i.1 j := ⟨r,fun ⦃_⦄ s => m _ (Table.lt s) s⟩
  have l : q ≤ j := le_of_not_gt (fun t => of_decide_eq_true w ((paid_back a t).mp p).2)
  exact List.mem_map.mpr ⟨(i.1,j),List.mem_filter.mpr ⟨at_front.mpr ⟨p,h⟩,decide_eq_true l⟩,rfl⟩

theorem inherit_costs (a : A.Return q z) (b : Inside A q z) (M : Sheet α) (H : Addr) :
    ((markedRows M A q (keptRows A q z H)).map cost).Sublist
      ((later q (frontSlots M A z H)).map cost) := by
  have e : ((keptRows A q z H).map Prod.fst).map (chargedRow M A q) =
      ((keptRows A q z H).map Prod.fst).map (chargedRow M A z) := by
    apply List.map_congr_left
    intro h t
    obtain ⟨i,y,rfl⟩ := List.mem_map.mp t
    have u := Table.lt (Table.root (at_front.mp (List.mem_filter.mp y).1).1.1)
    unfold chargedRow Sheet.nominal
    rw [M.old_eq u b]
  rw [later,frontSlots,List.filter_map]
  have t := (addresses a H).map (chargedRow M A z)
  rw [← e] at t
  simp only [markedRows,List.map_map] at *
  exact t

theorem early_paid_for (a : A.Return q z) (b : Inside A q z) (M : Sheet α) (H : Addr) :
    amount (preceding (ledger M A q H) (earlier q (ledger M A z H))) ≤
      amount (later q (ledger M A z H)) := by
  rw [ledger,ledger,later_reduce (front_order _ _ _ _),earlier_reduce (front_order _ _ _ _),
    old_parts a b M H,reduce_split]
  apply early_enough _ _ (inherit_costs a b M H)
  · rw [markedRows,OY.Desc,List.pairwise_map,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun i j t => payer_antitone (A.fits q)
      (at_front.mp (List.mem_filter.mp i).1).1 (at_front.mp (List.mem_filter.mp j).1).1
      (le_of_lt t)) (((rows_asc A q).filter _).filter _)
  exact (front_order M A z H).sublist (List.filter_sublist.map _)
end
end R5Z.Fee
