import R5ZHistPrefixScope
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

theorem shiftKey (h : Sync w d g j m v) (H : Forest) :
    relKey v.z (shift w d H) = kappa w d 1 (relKey m.z H) := by
  rw [h.index];simpa only [one_mul] using relKey_shift w d 1 m.z h.baseZ H

theorem testShift (h : Sync w d g j m v) (c : Column) (p : ℕ) (a : Key) :
    (j.gate v).test (priceRow v.z (move w d c)) (fee (shiftVal w d p) (kappa w d 1 a)) =
    (g.gate m).test (priceRow m.z c) (fee p a) := by
  have t : j.front ++ [j.lo] = fees w d (g.front ++ [g.lo]) := by
    rw [fees,List.map_append,List.map_singleton,h.lower]
    exact congrArg (· ++ [kappa w d 1 g.lo]) (List.append_singleton_inj.mp (by
      simpa only [Port.s,fees,List.map_append,List.map_singleton] using h.keysEq :
      j.front ++ [j.upper] = fees w d g.front ++ [kappa w d 1 g.upper])).1
  have eq (r : Row Key) : amount (moved w d r) = fees w d (amount r) := by
    rw [amount,moved_keys,amount,fees,nu_map (kappa_strictMono w d 1)]
  have eq' : amount (moved w d (priceRow m.z c) ++ [(shiftVal w d p,kappa w d 1 a)]) =
      fees w d (amount (priceRow m.z c ++ [(p,a)])) := by
    rw [← eq,moved,List.map_append];rfl
  have le (Q R : List Key) : fees w d Q ≤ fees w d R ↔ Q ≤ R := by rw [← not_lt,fees_lt,not_lt]
  rw [h.prices]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Gate.test,Port.gate,fee,ofLex_toLex,h.active,eq',eq,t,
    show j.front ++ [j.upper] = fees w d (g.front ++ [g.upper]) from h.keysEq,fees_lt,le]
  exact and_congr_right' ⟨decide_eq_true,of_decide_eq_true⟩

theorem oneSlot (h : Sync w d g j m v) (l : Column) (p : ℕ) (H : Forest)
    (r : (protect j n v.inner).cut (shift w d H) = ((protect g n m.inner).cut H).map (shift w d)) :
    (inside j v (protect j n v.inner) (move w d l) (shiftVal w d p)).cut (shift w d H) =
      ((inside g m (protect g n m.inner) l p).cut H).map (shift w d) := by
  rw [paid n h.left,paid n h.right,shiftKey h,testShift h,r,h.mounted];split <;> rfl
end R5Z.HistPrefix
