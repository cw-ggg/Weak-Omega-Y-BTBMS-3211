import R5ZFeeSignal
/-! 同一个二位判别式同时处理旧同胞及首败候选。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {q r x i j m : ℕ} {H h g : Addr}

theorem at_sep (h : records A (r+2) = sep H r) :
    A ground (r+1) (r+2) ∧ A (initial H r) r (r+2) := by
  exact ⟨((has (entry (r+1) ground)).mp (by rw [h];simp [sep])).bit,
    ((has (entry r (initial H r))).mp (by rw [h];simp [sep])).bit⟩

theorem stricter (p : LastPaid A r m H) (t : 0 < H.deg)
    (h : records A (r+2) ≤ sep H r) (b : A ground (r+1) (r+2)) (c : A (initial H r) r (r+2)) :
    records A (r+2) = sep H r := h.eq_or_lt.resolve_right fun e =>
  (start_lt H r).not_ge ((sep_low p t e b).second c)

theorem sep_first
    (h : records A (r+2) ≤ sep H r) (b : A g (r+1) (r+2)) : g ≤ ground := by
  rcases h.lt_or_eq with e|e
  · exact (sep_front e b).2 rfl
  exact ((has (entry (r+1) ground)).mp (by rw [e];simp [sep])).top b

theorem sep_bound (p : LastPaid A r m H) (t : 0 < H.deg) (y : records A (r+2) = sep H r)
    (v : A h i (r+2)) : h ≤ initial H r := by
  obtain ⟨a,b,_,u⟩ := cell_above v
  rw [y] at b
  rcases List.mem_cons.mp b with rfl|z
  · exact u.trans (((ground_gap p.paid.1 t).trans (start_lt H r)).le)
  obtain rfl := List.mem_singleton.mp z;exact u

theorem second_small (v : Quiet A q r ground (initial H r)) (l : q ≤ r)
    (h : records A (r+2) = sep H r) : records A (r+3) < signal (r+2) q := by
  obtain ⟨b,c⟩ := at_sep h
  by_cases w : A ground (r+2) (r+3)
  · exact signal_small (l.trans (by omega)) (v.silent b c w)
  cases e : records A (r+3) with
  | nil => exact List.Lex.nil
  | cons a V =>
    have y := ((has a).mp (by rw [e];exact List.mem_cons_self)).bit
    apply List.Lex.rel
    apply Prod.Lex.lt_iff.mpr
    left
    refine (Nat.lt_succ_iff.mp (Table.lt y)).lt_of_ne fun t => ?_
    have y' : A (ofLex a).2 (r+2) (r+3) := by
      change (ofLex a).1 = r+2 at t;exact (t ▸ y : col A (r+3) (ofLex a).2 (r+2))
    exact w (Table.lower y' (Table.dest b) (ground_le (Table.valid y')))

theorem two_iff :
    after A (r+1) < [sep H r,signal (r+2) q] ↔
      records A (r+2) ≤ sep H r ∧ (records A (r+2) = sep H r → records A (r+3) < signal (r+2) q) := by
  have miss : ∀ i, A.n ≤ i → records A i = [] := by
    intro x t
    exact List.eq_nil_iff_forall_not_mem.mpr (fun _ y => t.not_gt (Table.bound ((has _).mp y).bit))
  have e := after_len (A:=A) (p:=r+1)
  cases a : after A (r+1) with
  | nil =>
    rw [a,List.length_nil] at e
    rw [miss _ (by omega : A.n ≤ r+2)]
    simp [sep];exact Projection.nilLe _
  | cons u W =>
    have i : 0 < (after A (r+1)).length := by rw [a];simp
    have b := real i
    simp only [a,List.getElem_cons_zero] at b
    subst u
    have u : W < [signal (r+2) q] ↔ records A (r+3) < signal (r+2) q := by
      cases W with
      | nil =>
        rw [a,List.length_cons,List.length_nil] at e
        rw [miss _ (by omega : A.n ≤ r+3)]; simp [signal]
      | cons v W =>
        have j : 1 < (after A (r+1)).length := by rw [a];simp
        have b := real j
        simp only [a,List.getElem_cons_succ,List.getElem_cons_zero] at b
        subst v
        rw [List.cons_lt_cons_iff];simp
    rw [List.cons_lt_cons_iff,u]
    constructor
    · rintro (h|⟨h,t⟩)
      · exact ⟨h.le,fun f => (h.ne f).elim⟩
      exact ⟨h.le,fun _ => t⟩
    rintro ⟨h,t⟩;exact h.lt_or_eq.imp_right fun e => ⟨e,t e⟩

theorem quiet_test (p : LastPaid A r m H) (z : 0 < H.deg) (l : q ≤ r) :
    Quiet A q r ground (initial H r) ↔ after A (r+1) < [sep H r,signal (r+2) q] := by
  rw [two_iff]
  constructor
  · exact fun k => ⟨copy_bound p z k,second_small k l⟩
  rintro ⟨v,t⟩
  exact ⟨fun ⦃_⦄ => sep_first v,fun b c ⦃_ _⦄ => sep_bound p z (stricter p z v b c),
    fun b c w ⦃_ _⦄ => signal_open w (by omega) (t (stricter p z v b c))⟩

theorem raised_one (p : LastPaid A r m H) (s : Band A H r g) (t : 0 < g.deg) :
    raisedOne r g = initial H r := by
  cases s with
  | top => rw [raisedOne.eq_def,if_pos ((Table.le p.paid.1).trans_lt (Table.lt p.paid.1))]
  | mid s l v =>
    obtain ⟨e,y⟩ := group_tip p s.bit l v
    rw [e,raisedOne.eq_def,Addr.q_tip,if_neg (lt_irrefl _),initial,if_neg (by omega)]

theorem direct_test (p : LastPaid A r m H) (s : Band A H r g) (t : 0 < g.deg) :
    Quiet A r r ground (initial H r) ↔ after A (r+1) < limit (r+1) r g := by
  rw [limit,mirror,raised_one p s t]
  exact quiet_test p (t.trans_le (s.le p)) le_rfl

end
end R5Z.Fee
