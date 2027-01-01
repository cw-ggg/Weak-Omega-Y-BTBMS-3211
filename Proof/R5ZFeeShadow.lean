import R5ZFeeShadowEnd
/-! §7.3 有效次数降低的两种实账。主点按自身低前缀供给，末款和换父都在首低孩子结算。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open Classical OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}

theorem Pieces.Issuer.last_parent (p : Pieces.Issuer A x m H) (u : SlotMax A (x+1) x ground)
    (s : SlotMax A (x+1) m g) (w : ground < g) : PeakLate A m (x+1) m g := by
  refine ⟨le_rfl,⟨s.bit,fun ⦃_⦄ z => p.before_payer u w z⟩,?_⟩
  intro i h v y
  rcases lt_or_ge ground h with t|t
  · obtain rfl := le_antisymm v (p.before_payer u t y);exact s.high y
  exact t.trans w.le

/-- 直接以主点自身的原始行算前缀。第一真低子只提供末次或换往早父的后费。 -/
def adjusted (R : Receipts α) (A : Table) (x m : ℕ) (b g : Addr) :=
  credit (insideBill R.toSheet A x b g)
    (if Continued A (x+1) g then credit [mark m (pureFee g.deg)] (laterCharge R A (x+1) (g < ·))
    else R.owed (x+1) m g)

theorem lower_spec (p : Pieces.Issuer A x m H) (u : SlotMax A (x+1) x ground)
    (s : SlotMax A (x+1) m g) (w : 0 < g.deg) (a : ground ≤ b) (v : b < g) (R : Receipts α) :
    laterCharge R A (x+1) (b < ·) = adjusted R A x m b g := by
  have y := p.last_parent u s (a.trans_lt v)
  rw [adjusted,← p.lower_charges u R.toSheet s.bit a]
  split
  next z => exact high_turn R y.paid w v z
  next z => exact high_stop R (show LastPaid A (x+1) m g from
    ⟨y.paid,fun ⦃_ _⦄ h => le_of_not_gt fun t => z ⟨_,_,t,h⟩⟩) w v

structure Shadow (R : Receipts α) (A : Table) (stop : ℕ → ℕ) (x m : ℕ) (H g : Addr) : Prop where
  degree : 0 < g.deg ∧ g.deg < H.deg
  same : low g m = low H m
  lower : g < H
  reaches : PeakLate A m (x+1) m g
  inherits : ∀ b, ground ≤ b → insideRows A (x+1) b g = insideRows A x b g ∧
    insideBill R.toSheet A (x+1) b g = insideBill R.toSheet A x b g
  turn : ∀ ⦃i h⦄, g < h → A h i (x+1) → i < m
  finish : ¬ Continued A (x+1) g → LastPaid A (x+1) m g
  equal : ∀ b, ground ≤ b → b < g → published R A stop b x = adjusted R A x m b g

theorem shadow (p : Pieces.Issuer A x m H) (z : R.plus x) (e : Lowered A x m H) (stop : ℕ → ℕ) :
    ∃ g, Shadow R A stop x m H g := by
  obtain ⟨g,s,k,w,l⟩ := e.2
  have h := p.restored e.1 le_rfl p.direct.1.left s.bit
  have t := (p.last.high h).lt_of_ne (fun y => l.ne (congrArg Addr.deg y))
  have a := (ground_le (Table.valid h)).lt_of_ne (by rintro rfl;exact Nat.lt_irrefl _ w)
  have y := p.last_parent e.1 s a
  refine ⟨g,⟨w,l⟩,k,t,y,fun b u => ⟨p.lower_rows e.1 s.bit u,p.lower_charges e.1 R.toSheet s.bit u⟩,
    fun ⦃_ _⦄ v h => lt_of_not_ge fun n => v.not_ge (y.high n h),
    fun n => ⟨y.paid,fun ⦃_ _⦄ h => le_of_not_gt fun t => n ⟨_,_,t,h⟩⟩,?_⟩
  intro b u v
  rw [lower_paid p z e,published,lower_plain e]
  exact lower_spec p e.1 s w u v R
end
end R5Z.Fee
