import R5ZPhysShield

/-! 真整列上的保护判据。一个可递入的内价先按当前宿主读上下端点。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {F : Forest} {p e : ℕ} {Y : Fees Forest} {k : Key}
    {P : Stack} {c : Column} {l : List Atom} {w : Stop Forest}

/-- 区间外递入内价，区间内只保留最低端。`hh` 是总函数在不合规栈上的分支，
    在 `Scope.good` 的所有实际栈上由 `silent_mount` 消去。 -/
def inside (g : Port) (m : Scope) (w : Stop Forest) (c : Column) (p : ℕ) : Stop Forest :=
  if hh : w.cut (mount m.z g.upper) = none then
    if (g.gate m).test (priceRow m.z c) (fee p g.upper) then
      w.interval (mount m.z g.lo) (mount m.z g.upper) hh
    else w
  else w

def payment (g : Port) (m : Scope) (w : Stop Forest) (c : Column) :=
  Stop.byParent (inside g m w c)

def line (g : Port) (m : Scope) (w : Stop Forest) : Stop (Fees Forest) :=
  Pass.row (payment g m w) []

theorem rel_le (z : ℕ) (A B : Forest) : relKey z A ≤ relKey z B ↔ A ≤ B := by
  rw [← not_lt,← not_lt,relKey_lt_iff]

theorem inside_eq (h : m.good g.x) (quiet : w.cut (mount m.z g.upper) = none)
    (c : Column) (p : ℕ) (H : Forest) : (inside g m w c p).cut H =
      if (g.gate m).test (priceRow m.z c) (fee p (relKey m.z H)) then some (mount m.z g.lo)
      else w.cut H := by
  have hit := Nest.test (g.gate m) (priceRow m.z c) p (relKey m.z H)
  change _ ↔ (g.gate m).test (priceRow m.z c) (fee p g.upper) = true ∧
    g.lo ≤ relKey m.z H ∧ relKey m.z H ≤ g.upper at hit
  have lower : g.lo ≤ relKey m.z H ↔ mount m.z g.lo ≤ H := by
    rw [← rel_le m.z _ H,g.real_lo h.1]
  have upper : relKey m.z H ≤ g.upper ↔ H ≤ mount m.z g.upper := by
    rw [← rel_le m.z H _,g.real_hi h.1]
  rw [lower,upper] at hit
  simp only [inside,dif_pos quiet,hit]
  split
  · next t => simp [Stop.interval,Stop.protect,t]
  next t => simp [t]

theorem inactive (t : m.live p = false) (c : Column) : inside g m w c p = w := by
  have off : (g.gate m).test (priceRow m.z c) (fee p g.upper) = false := by
    apply Bool.eq_false_iff.mpr
    intro k
    exact Bool.eq_false_iff.mp t (Gate.at_slot.mp k).1
  unfold inside
  split
  · rw [if_neg (Bool.eq_false_iff.mp off)]
  rfl

theorem dormant_line (a : Dormant m e Y)
    (no : ∀ H, Silent m.inner (gwordAt (e+1) H) → w.cut H = none) (c : Column) :
    Pass.scan (payment g m w) c Y = none := by
  induction Y generalizing c with
  | nil => rfl
  | cons v L ih =>
    obtain ⟨off,q⟩ := a _ List.mem_cons_self
    have y : (payment g m w c).cut v = none := by
      change ((inside g m w c (ofLex v).1).cut (ofLex v).2).map _ = none
      rw [inactive off,no _ q];rfl
    rw [Pass.no y,ih (fun i t => a i (List.mem_cons_of_mem _ t))];rfl

end R5Z.Phys.Protect
