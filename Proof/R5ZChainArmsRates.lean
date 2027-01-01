import R5ZChainArmsCases

/-! 充分条件只约束弱表的直接父。允许在每一步后重新定价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OneY.Normalization (push)
open WeakE.Cover (Letter slide)
variable {T : Table} {h g u : Addr} {a x n i j t k : ℕ}

abbrev Rates := Addr → ℕ → ℕ → List Letter
variable {p s : Rates} {δ : List Letter}

def bills (T : Table) (p : Rates) : Graph := fun w y b =>
  ∃ h i j, 4 ≤ i ∧ RecordEdge T h i j ∧ y = j-2 ∧ b = i-2 ∧ w ≤ p h i j

def Rated (T : Table) (p : Rates) :=
  ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge T h i j → p h i j ≠ [] ∧ Small (p h i j) (i-2)

def cost (s : Rates) (x a k : ℕ) (u : Addr) (i j : ℕ) :=
  s (u.map (mv x a k)) (mv x a k i) (mv x a k j)

def stays (q : T.Peak x h a) (n k : ℕ) (u : Addr) (i j : ℕ) :=
  RecordEdge (term q n) (u.map (mv x a k)) (mv x a k i) (mv x a k j)

abbrev shifted (x a k : ℕ) := raisePrice (x-2) (a-2) k

structure RatesStep (q : T.Peak x h a) (n : ℕ) (p s : Rates) (δ : List Letter) : Prop where
  budget : Budget (x-2) δ (p h a x)
  old : ∀ ⦃u i j k⦄, k ≤ n → 4 ≤ i → j < x → RecordEdge T u i j → stays q n k u i j →
    cost s x a k u i j ≤ shifted x a k (p u i j)
  lower : ∀ ⦃u i k⦄, k < n → a < i → RecordEdge T u i x → u < h → stays q n k u i x →
    p u i x ≤ δ ∧ cost s x a k u i x ≤ shifted x a k (p u i x)
  root : ∀ ⦃u k⦄, k < n → RecordEdge q.down u a x → u < h → stays q n k u a x →
    ∃ w, w ≠ [] ∧ Small w (a-2) ∧ w ≤ δ ∧ cost s x a k u a x ≤ shifted x a k w

theorem adjust (l : 4 ≤ a) (y : 4 ≤ i) (k x : ℕ) :
    mv x a k i - 2 = slide (x-2) (a-2) k (i-2) := by
  have e : x-2-(a-2) = x-a := by omega
  unfold mv push slide OmegaY.Expansion.copiedKeyColumn;rw [e];split_ifs <;> omega

theorem adjust_end (l : 4 ≤ a) (d : a < x) (k : ℕ) :
    mv x a k x - 2 = x-2+k*(x-2-(a-2)) := by
  rw [show x-2-(a-2) = x-a by omega,show mv x a k x = x+k*(x-a) from push_right d.le];omega

theorem unmoved (l : 4 ≤ a) (y : 4 ≤ mv x a k i) : 4 ≤ i := by
  by_contra! b;rw [show mv x a k i = i from push_left (b.trans_le l)] at y;omega

theorem lower_bill (d : 4 ≤ i) (b : RecordEdge T u i j) : bills T p (p u i j) (j-2) (i-2) :=
  ⟨_,_,_,d,b,rfl,rfl,le_rfl⟩
end R5ZChainArms
