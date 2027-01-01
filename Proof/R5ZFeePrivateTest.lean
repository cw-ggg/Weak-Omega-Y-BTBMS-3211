import R5ZFeeDecoded
/-! §7.1–7.2 由严格记录的两列判别和单枚空双裸例外选择价型。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee.Pieces
open Classical OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {r f x m i d j : ℕ} {H h g : Addr}

structure Isolated (A : Table) (f m : ℕ) (h : Addr) : Prop where
  copy : records A (f+1) = mirror f m h
  body : SlotMax A (f+2) (f+1) ground
  old : SlotMax A (f+2) m secondRow
  dual : SlotMax A (f+2) 2 secondRow
  exit : ¬ A.BelowCol (f+1) (f+3)
  last : records A (f+3) ≠ mirror f m h

theorem mirror_low (e : records A (f+1) = mirror f m h) : SlotMax A (f+1) f ground := by
  have v := (has (entry f ground)).mp (by rw [e];simp [mirror])
  exact ⟨v.bit,fun ⦃_⦄ w => v.top w⟩

theorem Isolated.full (u : Isolated A f m h) (p : Issuer A f m h) : ¬ after A f < limit f m h := by
  intro a
  have l := Table.bound u.body.bit
  rw [after_cons (by omega : f+1 < A.n),u.copy,limit,List.cons_lt_cons_iff] at a
  have b := (a.resolve_left (lt_irrefl _)).2
  rw [after_cons (show f+1+1 < A.n from l),List.cons_lt_cons_iff] at b
  have t : records A (f+2) < signal (f+1) m := b.resolve_right (fun e => (List.not_lt_nil _ e.2).elim)
  exact first_lt.not_ge (signal_open u.body.bit (Table.lt p.last.paid.1 |>.trans (Nat.lt_succ_self _)) t le_rfl u.old.bit)

theorem full_at_second (w : A secondRow f (f+1)) (m : ℕ) (h : Addr) : ¬ after A f < limit f m h := by
  intro k
  rw [after_cons (Table.bound w),limit,List.cons_lt_cons_iff] at k
  have e : records A (f+1) ≤ mirror f m h := k.elim le_of_lt (fun v => v.1.le)
  obtain ⟨p,t,u⟩ := record_above w
  have s := sorted A (f+1)
  cases y : records A (f+1) with
  | nil => rw [y] at t;contradiction
  | cons a V =>
    rw [y] at e t s
    have l := (List.mem_cons.mp t).elim Eq.le (fun v => ((List.pairwise_cons.mp s).1 _ v).le)
    have v := (consLe.mp e).elim le_of_lt (fun h => h.1.le)
    have g : entry f secondRow ≤ entry f ground := u.trans (l.trans v)
    exact first_lt.not_ge ((Prod.Lex.le_iff.mp g).resolve_left (lt_irrefl _)).2

def pricePlus (A : Table) (f : ℕ) := ∃ m h, Issuer A f m h ∧ ¬ after A f < limit f m h ∧ ¬ Isolated A f m h

theorem price_plus (p : Issuer A f m h) :
    pricePlus A f ↔ ¬ after A f < limit f m h ∧ ¬ Isolated A f m h := by
  constructor
  · rintro ⟨i,g,v,w⟩
    obtain ⟨rfl,rfl⟩ := p.last.unique v.last
    exact w
  exact fun b => ⟨m,h,p,b⟩

theorem price_child (A : Table) : StrongChild A (pricePlus A) := by
  intro f m h _ p v
  exact (price_plus p).mpr ⟨full_at_second v m h,fun z => first_lt.not_ge ((mirror_low z.copy).high v)⟩
end
end R5Z.Fee.Pieces
