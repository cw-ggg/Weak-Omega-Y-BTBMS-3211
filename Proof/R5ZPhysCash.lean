import R5ZPhysPriceSplit

/-! 价格窗口由旧表低地址整价、剩词首件和数值不等式产生。无须供应余行见证。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.OY R5Z.OY.Physical R5Z.PhysBT
open OmegaY.Normalization.Scale (Table Addr Fits col)
noncomputable section
variable {A : Table} {S : Stack} {i q : ℕ} {fee : ℕ → Addr → Key} {b : Addr}
  {C P : List (Token Key)} {W : List Key} {active : ℕ → Prop}

def lowerCost (A : Table) (fee : ℕ → Addr → Key) (q : ℕ) (b : Addr) :=
  gross A fee (· ≤ b) (trace_exists (A.fits q) (· ≤ b) q).choose

theorem lower_eq {Y : List ℕ} (t : Trace (col A q) q (· ≤ b) Y) :
    lowerCost A fee q b = gross A fee (· ≤ b) Y := by
  unfold lowerCost
  rw [(trace_unique (A.fits q)).unique (trace_exists (A.fits q) (· ≤ b) q).choose_spec t]

/-- 实额 W 在旧低行整价前缀 P 与按同父扣除 P 后首笔的累计之间。
    只在有未读槽时检验，所有输入均由旧列与这一次查询确定。 -/
def InCash (P C : List (Token Key)) (W : List Key) :=
  P < C ∧ OY.Physical.amount P ≤ W ∧
    ∀ a T, debit P C = a :: T → W ≤ credit (OY.Physical.amount P) [cost a]

theorem cash_window (old : Previous A fee S) (live : ∀ ⦃i⦄, active i → i < S.length)
    (sorted : ∀ ⦃i⦄, active i → Noninc (prices S i))
    (test : ∀ ⦃i⦄, active i → W < OY.Physical.amount (prices S i) →
      InCash (lowerCost A fee i b) (prices S i) W) :
    Window A b (prices S) active W fee := by
  intro i y
  rcases le_or_gt (OY.Physical.amount (prices S i)) W with l|l
  · exact .inl l
  obtain ⟨X,t,w⟩ := old _ (live y)
  obtain ⟨Y,v,g⟩ := split_gross (A.fits i) t w b
  dsimp only at g
  rw [show (fun g : Addr => True ∧ g ≤ b) = (· ≤ b) from funext fun _ => propext (and_iff_right trivial)] at v g
  have check := test y l
  rw [lower_eq v] at check
  obtain ⟨m,Z,D,z,r,e,k⟩ := g.resolve_left check.1.not_ge
  rw [show (fun g : Addr => True ∧ b < g) = (b < ·) from funext fun _ => propext (and_iff_right trivial)] at z r
  obtain ⟨a,T,rfl⟩ := r.starts (A.fits i) z
  exact .inr ⟨m,Z,_,a,T,z,r,e,gross_desc (A.fits i) v,suffix_desc (sorted y) e,k,check.2.1,
    check.2.2 (tag m a) T (by rw [e,debit_credit])⟩

theorem prices_sorted {E : Forest} {c : ColAddr} (std : IsStd E) (s : StackAt E c S)
    (l : i < S.length) : Noninc (prices S i) := by
  obtain ⟨u,r,_⟩ := s.slot i l
  rw [prices,s.earlier r]
  exact native_order std u


end
end R5Z.Phys
