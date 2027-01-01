import R5ZHistRunMask
/-! 同胞实列的比较在写回以后和更高门以后仍可用。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i : ℕ} {P R T : Stack} {a b c : Column} {D G H F : Forest} {Q : List Key}

theorem first_of (v : G.cols.head? = some a) : ∃ T, G = forest (a::T) := by
  cases G with
  | node B => obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp v;exact ⟨T,congrArg forest e⟩

theorem first_le (u : D ≤ H) (v : D.cols.head? = some a) :
    ∃ b, H.cols.head? = some b ∧ single a ≤ single b := by
  obtain ⟨T,rfl⟩ := first_of v
  cases H with
  | node B =>
    cases B with
    | nil => exact (u.not_gt (show forest [] < forest (a::T) from rfl)).elim
    | cons b B => exact ⟨_,rfl,le_of_not_gt fun k => u.not_gt (head_lt k _ _)⟩

theorem le_first (t : Pays (priceRow (x+1) b) x Q) : Q ≤ firstBill x b := by
  obtain ⟨V,u,l⟩ := t
  obtain ⟨T,e⟩ := prefix_first u
  exact (l.trans (OY.pre_le _ _)).trans_eq e

theorem first_parents (e : Earlier (x+1) b) : ∀ u ∈ priceRow (x+1) b, u.1 ≤ x := by
  intro u m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  exact Nat.le_of_lt_succ (e _ h)

theorem first_mono (e : Earlier (x+1) b) (l : single a ≤ single b) : firstBill x a ≤ firstBill x b :=
  le_first ((show Pays (priceRow (x+1) a) x (firstBill x a) from
    ⟨_,full_bill _ _,le_rfl⟩).raise ((price_le _ _ _).mp l) (first_parents e))

theorem early_head (ord : Rows (x+1) G) : HeadEarly x G := by
  intro u T eq
  rw [eq] at ord
  exact (ord _ _ _ (here _ [] _ _)).1

/-- 只比较确实从 x 开头的列，不比较转父后的累计。 -/
def Siblings (x : ℕ) (G : Forest) :=
  ∀ B c F, Place (x+1) G B c F → PhysBT.parent (priceRow (x+1+B.length) c) 0 = some x →
    ∀ a, G.cols.head? = some a → tokens (priceRow (x+1+B.length) c) ≤ tokens (priceRow (x+1) a)

theorem leading (ord : Rows (x+1) G) (s : Siblings x G) (first : G.cols.head? = some a) :
    Direct x (x+1) G (firstBill x a) := by
  obtain ⟨T,hd⟩ := first_of first
  have e := early_head ord _ _ hd
  intro B c F v f
  have n := (ord _ _ _ v).2
  apply le_of_not_gt
  intro bad
  obtain ⟨U,pre,lt⟩ := over_bill n ((charge_over _).mp bad)
  have pay : Pays (priceRow (x+1+B.length) c) x U := ⟨_,pre,le_rfl⟩
  exact lt.not_ge (le_first (pay.raise (s _ _ _ v f _ first) (first_parents e)))

theorem costs (ord : Rows (x+1) G) (s : Siblings x G) (sw : Switch x (x+1) G)
    (le : G ≤ H) (f : HeadEarly x H) : Costs x G H := by
  intro B c F v i pay
  obtain ⟨a,ha⟩ : ∃ a, G.cols.head? = some a := by
    cases G with
    | node T => cases T with
      | nil => exact (empty_no_place v).elim
      | cons a T => exact ⟨_,rfl⟩
  obtain ⟨b,hb,k⟩ := first_le le ha
  obtain ⟨_,y⟩ := first_of hb
  exact ⟨_,hb,(limit ord sw (leading ord s ha) _ _ _ v _ pay).trans (first_mono (f _ _ y) k)⟩

theorem forest_prefix (h : D.cols <+: H.cols) : D ≤ H := by
  obtain ⟨T,e⟩ := h
  cases D;cases H
  simp only [Tree.cols] at e
  rw [← e,board_le];simp [board,OY.pre_le]

end R5Z.HistRun
