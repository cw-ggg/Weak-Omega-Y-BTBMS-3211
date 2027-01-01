import R5ZFrontProtectMenu
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
variable {f : ℕ → ℕ}
local notation "wt" => (fun c : Column => f c.length + 1)

/-- 每个根只查整份日志的净变化。可以加列，所用权重只依赖列的实槽数。 -/
def Spent (A R : Stack) (f : ℕ → ℕ) := ∀ B c T, ScanTo A R B (c::T) → Public (B ++ [c]) B.length →
  let D := PhysBT.body B.length T
  ∀ L, execute B c D = some L →
    ((finalBody B.length D L).cols.map (fun c => f c.length + 1)).sum <
      (D.cols.map (fun c => f c.length + 1)).sum + (f c.length + 1)

theorem weight_move (f : ℕ → ℕ) (x n : ℕ) (F : Forest) :
    ((shift x n F).cols.map (fun c => f c.length + 1)).sum = (F.cols.map (fun c => f c.length + 1)).sum := by
  simp [PhysBT.shift_cols,List.map_map,Function.comp_def,move,mapCol_eq_map]

theorem spent_finite (h : Spent A R f) : Bounded A R := by
  have law : ∀ B T, ScanTo A R B T → B.length + (T.map wt).sum ≤ A.length + (R.map wt).sum := by
    intro B T tr
    induction tr with
    | start => exact le_rfl
    | pass _ _ ih => simp only [List.length_append,List.length_singleton,List.map_cons,List.sum_cons] at *;omega
    | @apply B T c L F tr pub run split ih =>
      have k := h _ _ _ tr pub _ run
      change ((finalBody B.length (PhysBT.body B.length T) L).cols.map wt).sum <
        ((PhysBT.body B.length T).cols.map wt).sum + (f c.length + 1) at k
      have lay := congrArg (fun U : Stack => (U.map wt).sum) split
      simp only [List.map_append,List.sum_append,weight_move,List.length_append,List.length_singleton,
        List.map_cons,List.sum_cons] at lay ih ⊢
      omega
  exact ⟨_,fun _ _ tr => (Nat.le_add_right _ _).trans (law _ _ tr)⟩

def AtVisits (A R : Stack) := ∀ B c T, ScanTo A R B (c::T) →
  (∀ e ∈ c, NoKeys (B ++ [c]) e.2.cols) ∧
    (Public (B ++ [c]) B.length → LocalTests B c (PhysBT.body B.length T))

theorem visits (rows : RowsOK A (forest R)) (h : AtVisits A R) : GuardTests A R := by
  intro B c T tr
  obtain ⟨u,test⟩ := h _ _ _ tr
  refine ⟨u,?_⟩
  intro pub
  have cur := scan_rows rows tr
  obtain ⟨st,en,store,_⟩ := cur.enter pub
  have rank := cur.inside.legal.2.2
  rw [List.length_append,List.length_singleton] at rank
  exact checks st en rank store (test pub)

/-- 每根处理刚结束时检查本位。后续同层访问不再改变第一列。 -/
def Highest (A R : Stack) := ∀ B c T, ScanTo A R B (c::T) →
  (∀ e ∈ c, TopRest (B ++ [c]) e.2.cols) ∧
  (Public (B ++ [c]) B.length → mark (priceRow B.length c) = none ∧
    ∀ L, execute B c (PhysBT.body B.length T) = some L → ∀ F,
      T = (PhysBT.body B.length T).cols ++ (shift (B.length+1) (PhysBT.body B.length T).cols.length F).cols →
      let J := finalBody B.length (PhysBT.body B.length T) L
      pureTop B.length c (forest (J.cols ++ (shift (B.length+1) J.cols.length F).cols)) = none)

theorem head_same (u : Pre ReadGuard A R T) : R.head? = T.head? := by cases u <;> rfl

theorem highest (h : Highest A R) (tr : ScanTo A R B T) (u : Pre ReadGuard B T U) : TopRest B U := by
  induction u with
  | nil => exact .nil
  | @cons B T S U c act _ tail _ ih =>
    obtain ⟨slots,test⟩ := h _ _ _ tr
    apply TopRest.cons _ slots
    · apply ih
      rcases act with ⟨off,rfl⟩|⟨pub,_,F,⟨L,run,rfl⟩,e,rfl⟩
      · exact .pass tr off
      exact .apply tr pub run e
    intro pub
    obtain ⟨m,q⟩ := test pub
    obtain ⟨_,_,F,⟨L,run,rfl⟩,e,rfl⟩ := act.resolve_left (fun y => y.1 pub)
    refine ⟨m,?_⟩
    rw [pureTop,forest,Tree.cols,← head_same tail];exact q _ run _ e
end R5ZFrontProtect
