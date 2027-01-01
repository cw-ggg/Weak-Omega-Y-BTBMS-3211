import R5ZBTGate
import R5ZBTGuard
import R5ZBTTop

/-! 把费用词按真实宿主装回原生 BTBMS 列。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan

def mount (x : ℕ) (k : Key) : Forest :=
  k.map fun a => if a.1 then x+a.2 else a.2

def rebuild (x : ℕ) (c : Row Key) : Column := c.map fun a => (a.1, mount x a.2)

theorem mount_relative (x d : ℕ) (H : Forest) :
    mount (x+d) (relKey x H) = shift x d H := by
  rw [mount,relKey,treeMap_map,shift]
  congr 1
  funext p
  simp only [Function.comp_apply,shiftVal]
  by_cases h : p < x
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mp h]; omega

theorem rebuild_relative (x : ℕ) (c : Column) : rebuild x (priceRow x c) = c := by
  have a (H : Forest) : mount x (relKey x H) = H := (mount_relative x 0 H).trans (shift_zero x H)
  simp [rebuild,priceRow,Function.comp_def,a]

theorem key_remount {x y : ℕ} (h : x ≤ y) (H : Forest) :
    relKey y (mount y (relKey x H)) = relKey x H := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mount_relative]
  have k := Closure.relKey_shift x d 1 x le_rfl H
  rw [one_mul,Closure.kappa_fix _ _ _ _ le_rfl] at k
  exact k

theorem remount {x y : ℕ} (h : x ≤ y) {c : Row Key} (e : Early x (keys c)) :
    priceRow y (rebuild y c) = c := by
  rw [priceRow,rebuild,List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  rintro ⟨p,k⟩ m
  obtain ⟨H,rfl⟩ := e k (List.mem_map.mpr ⟨(p,k),m,rfl⟩)
  simp [key_remount h]

/-- 真实首列，含未删的原父，作为一列森林参与整棵比较。 -/
def headColumn (x y : ℕ) (c : Column) (s : List Key) :=
  rebuild y (reply x (priceRow x c) s)

theorem head_relative {x y : ℕ} (h : x ≤ y) (c : Column) {s : List Key} (e : Early x s) :
    priceRow y (headColumn x y c s) = reply x (priceRow x c) s := by
  apply remount h
  rw [reply,keys_append,keys_bill,rest,keys_drop]
  intro k m
  rcases List.mem_append.mp m with a | a
  · exact e k a
  · exact earlyKeys x c k (List.mem_of_mem_drop a)

theorem head_paid {x y : ℕ} (h : x ≤ y) (c : Column) {s t : List Key} (e : Early x s)
    (hs : Noninc s) (ht : Noninc t) (ne : t ≠ []) :
    let new := priceRow y (headColumn x y c s)
    (f new t = if t ≤ s then some x else f (priceRow x c) t) ∧
    (g new t = if t < s then some x else g (priceRow x c) t) := by
  rw [head_relative h c e]
  exact ⟨f_reply _ _ hs ht ne,g_reply _ _ hs ht⟩

/-- 单裸低接的原生首列。 -/
def lowColumn (x : ℕ) (c : Column) := (x,Tree.empty) :: rebuild (x+1) (priceRow x c)

theorem low_shift (x : ℕ) (c : Column) : lowColumn x c =
    (x,Tree.empty) :: c.map (fun a => (a.1,shift x 1 a.2)) := by
  simp [lowColumn,rebuild,priceRow,Function.comp_def,mount_relative]

/-- 附高每个旧父都单独保留。第一笔为正时，额外的首裸立即被吸收。 -/
theorem low_as_head (x : ℕ) {c : Column} (posFee : [Tree.empty] < cutQuery (keys (priceRow x c)) 1)
    : lowColumn x c = headColumn x (x+1) c [Tree.empty] := by
  have eq : pos (priceRow x c) [Tree.empty] = 0 := by
    apply cursor_unique (by simp [Noninc]) (Nat.zero_le _)
    · exact not_lt.mp (List.not_lt_nil _)
    · exact fun _ => posFee
  rw [headColumn,reply,rest,eq,List.drop_zero]
  rfl


theorem low_rest (x : ℕ) {c : Column} (posFee : [Tree.empty] < cutQuery (keys (priceRow x c)) 1)
    {t : List Key} (ht : Noninc t) (le : [Tree.empty] ≤ t) :
    rest (priceRow (x+1) (lowColumn x c)) t = rest (priceRow x c) t := by
  have hs : Noninc ([Tree.empty] : List Key) := by simp [Noninc]
  have e : Early x [Tree.empty] := by
    intro k m
    rw [List.mem_singleton] at m
    exact ⟨Tree.empty,m⟩
  rw [low_as_head x posFee, head_relative (Nat.le_succ x) c e]
  have a : amount (bill x [Tree.empty]) = ([Tree.empty] : List Key) := by
    rw [amount,keys_bill,nu_of_noninc hs]
  have z := rest_rebase (priceRow x c) (bill x [Tree.empty]) ht (a.le.trans le)
  rw [a] at z
  exact z

def lowHead (x : ℕ) (c : Column) : Forest := Tree.node [lowColumn x c]

/-- 在真实列的低接首列上应用局部反演。 -/
theorem low_roundtrip (x : ℕ) (c : Column) (force : Bool) (a : Forest) (w : List Whole)
    (h : BelowHead (lowHead x c) w) (b : peek (lowHead x c) w ≤ shift x 1 a) :
    lowBack force x (lowHead x c) (lowForward force x (lowHead x c) a w) = (a,w) :=
  low_left force x _ a w h b

end R5Z.BT
