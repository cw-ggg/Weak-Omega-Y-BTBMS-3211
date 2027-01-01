import R5ZHistoryTerminal
/-! 等额直接孩子若还要补列，未撤最高额处的 (6.8) 确实不成立。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x i j d : ℕ} {S A : Stack} {D H : Forest} {L : Log} {c v u : Column}

theorem moved_front (x d : ℕ) (v : Column) :
    firstBill (x+d) (move x d v) = fees x d (firstBill x v) := by
  have m := moved_inner d (Nat.le_succ x) v
  unfold PhysBT.row at m
  rw [show x.succ+d = x+d+1 by omega] at m
  rw [firstBill,firstBill,m]
  generalize priceRow (x+1) v = R
  induction R with
  | nil => rfl
  | cons a R ih =>
    have r : (stepSlot x d a).1 = x+d ↔ a.1 = x := by
      change shiftVal x d a.1 = x+d ↔ _
      rw [← show shiftVal x d x = x+d by rw [shiftVal,if_pos le_rfl]]
      exact (ker_shiftVal_strictMono x d).injective.eq_iff
    simp only [moved,List.map_cons,List.takeWhile_cons,beq_iff_eq,r] at ih ⊢
    split
    · change (stepSlot x d a).2 :: _ = kappa x d 1 a.2 :: _
      exact congrArg ((kappa x d 1 a.2) :: ·) ih
    rfl

theorem price_le (x : ℕ) (a b : Column) :
    forest [a] ≤ forest [b] ↔ tokens (priceRow x a) ≤ tokens (priceRow x b) := by
  rw [← not_lt,← not_lt,single_price x]

def HeadEarly (x : ℕ) (H : Forest) := ∀ u U, H = forest (u::U) → Earlier (x+1) u

theorem pending_strict (cap : ActualCap x (S[x]?.getD []) H) (valid : HeadEarly x H)
    (p : Pending x S c i) (nx : nextMin S.length c = some v) (l : x ≤ S.length) :
    shift x (S.length-x) H < forest (closeLevel S.length c) := by
  obtain ⟨j,m,_,_,clear,_⟩ := p
  obtain ⟨k,n,r⟩ := next_row nx
  have lt := clear k n
  rw [close_eq,nx]
  cases H with
  | node R =>
    cases R with
    | nil => rfl
    | cons a R =>
      apply head_lt (c := move x (S.length-x) a) (a := v)
      by_contra! bad
      have high : Pays (priceRow (S.length+1) v) S.length (due (priceRow S.length c) k) := by
        rw [r,minRow];exact ⟨_,List.prefix_append _ _,le_rfl⟩
      have before : ∀ y ∈ priceRow (S.length+1) (move x (S.length-x) a), y.1 ≤ S.length := by
        intro y t
        obtain ⟨b,g,rfl⟩ := List.mem_map.mp t
        rw [move,mapCol_eq_map] at g
        obtain ⟨b,tb,rfl⟩ := List.mem_map.mp g
        have z := valid a R rfl _ tb
        change shiftVal x (S.length-x) b.1 ≤ S.length
        rw [shiftVal];split <;> omega
      obtain ⟨V,pre,b⟩ := high.raise ((price_le _ _ _).mp bad) before
      have e := moved_front x (S.length-x) a
      rw [Nat.add_sub_of_le l] at e
      obtain ⟨T,h⟩ := prefix_first pre
      have le := cap j m a rfl
      have y := (fees_lt x (S.length-x) _ _).not.mpr le.not_gt
      rw [fees,early_fixed _ le_rfl (due_early _)] at y
      exact y (lt.trans_le ((b.trans (R5Z.OY.pre_le _ T)).trans_eq (h.trans e)))

/-- 较晚的首欠处必有真实后续时，等额例外是充要的，冻结时点也无法提前通过。 -/
theorem terminal_iff (steps : Schedule A u D L H) (rd : S[A.length]?.getD [] = u)
    (well : Earlier S.length c) (n : Noninc (tokens (priceRow S.length c)))
    (e : Exit S c i A.length) (t : Needed S c i A.length) (h : Covers A.length H S c)
    (nx : nextMin S.length c = some v) (cap : ActualCap A.length u H) (valid : HeadEarly A.length H)
    (eu : Earlier A.length u) (low : forest (closeLevel A.length u) ≤ D) :
    PhysBT.Bound A.length D L S c i (forest (closeLevel S.length c)) ↔ ¬Pending A.length S c i := by
  constructor
  · intro b p
    have ⟨_,_,l,w,_⟩ := e
    rw [← rd] at cap
    exact (pending_strict cap valid p nx ((walk_le w).trans l.le)).not_ge
      (b.trans (shift_le_shift_D3 _ _ (steps.between _).2))
  exact (terminal steps rd well n e t h (fun _ _ _ => ⟨cap,eu,low⟩)).resolve_right

end R5Z.History
