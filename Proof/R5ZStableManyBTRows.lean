import R5ZStableManyBTLedger
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 访问同层余表时继承的全部条件。未撤保护门 Exact 在此另查。 -/
structure RowsOK (A : Stack) (D : Forest) : Prop where
  sound : Sound A
  legal : Legal A.length D
  sealed : Sealed A D
  upper : Ceilings A D.cols
  shape : Nested A.length D
  paid : Paid [] A.length D
  ledger : Ledger A D.cols
  old : FourthRows A D.cols

theorem RowsOK.tail (h : RowsOK A (forest (b::R))) : RowsOK (A ++ [b]) (forest R) := by
  have k := h.legal
  exact ⟨sound_head h.sound k.1,by simpa using advance k,(seal_cons.mp h.sealed).2.2,
    (ceilings_cons.mp h.upper).2,by simpa using (nested_cons.mp h.shape).2,
    by simpa using (paid_cons.mp h.paid).2,(ledger_cons.mp h.ledger).2,(fourths_cons.mp h.old).2⟩

theorem RowsOK.drop (h : RowsOK A (forest (P ++ R))) : RowsOK (A ++ P) (forest R) := by
  induction P generalizing A with
  | nil => simpa using h
  | cons a P ih => simpa using ih h.tail

theorem RowsOK.unshift (g : Gap w d A B) (h : RowsOK B (shift w d D)) (sound : Sound A) : RowsOK A D := by
  obtain ⟨_,l,s,u,n,p,r,q⟩ := h
  rw [g.len] at l n p
  rw [PhysBT.shift_cols] at u r q
  exact ⟨sound,(Legal.move_iff g.start).mp l,g.seal.mp s,(ceilings_move g).mp u,
    (nested_move g.start).mp n,(paid_shift (M:=[]) g.start).mp p,(ledger_move g).mp r,(fourths_move g).mp q⟩

theorem RowsOK.part (h : RowsOK A (forest R)) (pre : D.cols <+: R) (se : Sealed A D) : RowsOK A D := by
  obtain ⟨T,rfl⟩ := pre
  refine ⟨h.sound,h.legal.part (P:=[]) (List.prefix_append _ _),se,ceilings_take h.upper,?_,?_,
    ledger_prefix h.ledger (List.prefix_append _ _),fourths_prefix h.old (List.prefix_append _ _)⟩
  · simpa only [unpack] using (nested_append.mp h.shape).1
  simpa only [unpack] using (paid_append.mp h.paid).1

theorem next_below (m : nextMin z c = some a) (k : single a ≤ single b) : PhysBT.below z b = true := by
  have f := (first_parent (z+1)).mpr (next_first m)
  obtain ⟨r,Y,e⟩ := (head_iff _ _).mp f
  have v := (price_le (z+1) _ _).mp k
  rw [e] at v
  cases b with
  | nil => exact ((List.nil_lt_cons _ _).not_ge v).elim
  | cons u b =>
    rw [priceRow,List.map_cons,tokens_cons] at v
    apply decide_eq_true
    rcases cons_cases v with l|⟨h,_⟩
    · exact (Prod.Lex.le_iff.mp l.le).elim le_of_lt fun t => t.1.le
    exact (Prod.Lex.le_iff.mp h.le).elim le_of_lt fun t => t.1.le

theorem seal_section (s : Sealed A (forest R)) (l : x ≤ A.length) : Sealed A (PhysBT.body x R) := by
  induction R generalizing A with
  | nil => exact seal_empty _
  | cons c R ih =>
    obtain ⟨slots,n,t⟩ := seal_cons.mp s
    rw [PhysBT.body,List.takeWhile_cons];split
    · refine seal_cons.mpr ⟨slots,?_,ih t (by simp;omega)⟩
      intro a pub m
      obtain ⟨r,U,rfl,k⟩ := n a pub m
      have v := next_below m k
      have y : PhysBT.below x r = true := by
        cases r with
        | nil => contradiction
        | cons b R => exact decide_eq_true (l.trans (of_decide_eq_true v))
      rw [List.takeWhile_cons,if_pos y];exact ⟨_,_,rfl,k⟩
    exact seal_empty _

theorem seal_enter (s : Sealed A (forest (b::R))) :
    Sealed A (forest (b::(PhysBT.body A.length R).cols)) := by
  obtain ⟨slots,n,t⟩ := seal_cons.mp s
  rw [seal_cons,unpack]
  refine ⟨slots,?_,seal_section t (by simp)⟩
  intro a pub m
  obtain ⟨r,U,rfl,k⟩ := n a pub m
  have v := next_below m k
  rw [PhysBT.body,Tree.cols,List.takeWhile_cons,if_pos v];exact ⟨_,_,rfl,k⟩
end R5ZStableManyBT
