import R5ZFrontBTWindowSource
import R5ZFrontBTReturn

/-! 水平表中每个槽相对于本列宿主的上界。允许任意深度的附件和非紧前父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZFrontBTWindow (height relative)
open R5ZRaisedBT (twice)
variable {z w d n p : ℕ} {F G : Forest} {a b : Column} {P R T : Stack}

def Capped (z : ℕ) (F : Forest) := ∃ n, F ≤ height z n
def Prices (z : ℕ) (a : Column) := ∀ p F, (p,F) ∈ a → Capped z F
def Table (z : ℕ) (R : Stack) := ∀ P a T, R = P ++ a::T → Prices (z+P.length) a

theorem capped_iff : Capped z F ↔ ∃ n, relKey z F < pureFee n := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n+1,?_⟩
    have u : relKey z F ≤ pureFee n := by rw [← relative z,← not_lt,relKey_lt_iff];exact h.not_gt
    exact u.trans_lt (pure_mono (Nat.lt_succ_self _))
  rintro ⟨n,h⟩
  rw [← relative z,relKey_lt_iff] at h
  exact ⟨_,h.le⟩

theorem bare (z : ℕ) : Capped z Tree.empty := ⟨0,le_rfl⟩

theorem shifted (l : w ≤ z) (n d : ℕ) : shift w d (height z n) = height (z+d) n := by
  simp only [shift,height,Tree.map,treeMapCols_eq_map,List.map_replicate,twice,treeMapCol_eq_map,
    List.map_cons,List.map_nil,shiftVal,if_pos l]
  rfl

theorem capped_shift (l : w ≤ z) : Capped (z+d) (shift w d F) ↔ Capped z F := by
  unfold Capped
  apply exists_congr
  intro n
  rw [← shifted l,← not_lt,shift_lt_shift,not_lt]

theorem prices_move (l : w ≤ z) : Prices (z+d) (move w d a) ↔ Prices z a := by
  rw [move,mapCol_eq_map]
  constructor
  · intro h p F m
    exact (capped_shift l).mp (h _ _ (List.mem_map_of_mem m))
  intro h _ _ m
  obtain ⟨⟨p,F⟩,u,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (capped_shift l).mpr (h p F u)

theorem Table.nil (z : ℕ) : Table z [] := by intro _ _ _ e;simp at e

theorem table_cons : Table z (a::R) ↔ Prices z a ∧ Table (z+1) R := by
  constructor
  · intro h
    refine ⟨h [] _ _ rfl,?_⟩
    rintro P b T rfl
    rw [show z+1+P.length = z+(a::P).length by simp;omega]
    exact h (a::P) b T rfl
  rintro ⟨x,y⟩ (_|⟨c,P⟩) b T e
  · cases e;exact x
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  rw [show z+(a::P).length=z+1+P.length by simp;omega]
  exact y _ _ _ rfl

theorem table_append : Table z (P ++ R) ↔ Table z P ∧ Table (z+P.length) R := by
  induction P generalizing z with
  | nil => simp [Table.nil]
  | cons a P ih =>
    rw [List.cons_append,table_cons,table_cons,ih,← and_assoc,
      show z+(a::P).length=z+1+P.length by simp;omega]

theorem table_map (l : w ≤ z) : Table (z+d) (R.map (move w d)) ↔ Table z R := by
  induction R generalizing z with
  | nil => exact iff_of_true (.nil _) (.nil _)
  | cons a R ih =>
    rw [List.map_cons,table_cons,table_cons,prices_move l,Nat.add_right_comm z d 1,ih (by omega)]

theorem table_shift (l : w ≤ z) : Table (z+d) (shift w d F).cols ↔ Table z F.cols := by
  rw [PhysBT.shift_cols,table_map l]

theorem table_split : Table z (P ++ (shift z P.length F).cols) ↔ Table z P ∧ Table z F.cols := by
  rw [table_append,table_shift le_rfl]

theorem Table.prefix (h : Table z R) (v : P <+: R) : Table z P := by
  obtain ⟨T,rfl⟩ := v;exact (table_append.mp h).1

theorem Prices.test (h : Prices z a) : freshTest z (priceRow z a) = true := by
  cases a with
  | nil => rfl
  | cons e a =>
    obtain ⟨p,F⟩ := e
    obtain ⟨_,b⟩ := capped_iff.mp (h p F (.head _))
    exact decide_eq_true (fun _ => shorten_pure b)

theorem Table.first (h : Table z R) : freshTest z (priceRow z (R.head?.getD [])) = true := by
  cases R with
  | nil => rfl
  | cons => exact (table_cons.mp h).1.test

end R5ZFrontFresh
