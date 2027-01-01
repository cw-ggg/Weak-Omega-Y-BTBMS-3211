import R5ZSelfPassBTPass
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

/-- 附高只有单、双裸列时，所有内部累计至多两裸。以当前层取静态菜单。 -/
def scanKeys (x : ℕ) (R : Stack) : Menu :=
  if (R.head?.bind fun a => PhysBT.parent (priceRow (x+1) a) 0) = some x then
    let xs := R.zipIdx.flatMap (fun p => rowFees (x+1+p.2) p.1)
    let ys := xs.filter (fun t => decide (two < t) && t.all (early x))
    ys.dedup.insertionSort (· ≤ ·)
  else []

theorem scan_spec {R : Stack} (small : ∀ b ∈ R, ∀ e ∈ b, R5ZFullBTPair.Small e.2) (x : ℕ) :
    scanKeys x R = menu x (forest R) := by
  unfold scanKeys menu
  rw [Tree.cols];split
  · apply List.Pairwise.eq_of_mem_iff _ (candidates_sorted _ _)
    · intro s
      rw [List.mem_insertionSort,List.mem_dedup,List.mem_filter,Bool.and_eq_true,
        decide_eq_true_eq,List.all_eq_true,candidate_iff,List.mem_flatMap]
      simp only [early_represented,Early]
      constructor
      · rintro ⟨⟨⟨a,i⟩,m,u⟩,v⟩
        have e : R[i]? = some a := List.mem_zipIdx_iff_getElem?.mp m
        have l := (List.getElem?_eq_some_iff.mp e).1
        refine ⟨⟨_,_,_,⟨_,_,.here e⟩,?_⟩,v⟩
        rw [Tree.cols,List.length_take,min_eq_left l.le];exact u
      rintro ⟨⟨B,c,F,v,m⟩,hi,er⟩
      obtain ⟨Y,e⟩ := R5ZFullBTPair.surface small v m hi
      refine ⟨⟨(c,B.length),List.mem_zipIdx_iff_getElem?.mpr ?_,m⟩,hi,er⟩
      simp [e]
    dsimp only
    generalize (List.filter _ _ : Menu) = L
    have n := (List.perm_insertionSort (· ≤ ·) L.dedup).nodup_iff.mpr (List.nodup_dedup _)
    exact ((List.pairwise_insertionSort (· ≤ ·) L.dedup).and n).imp fun h => h.1.lt_of_ne h.2
  rfl

open R5Z.HistStart.Bare (bar) in
def simple (F : Forest) : Bool :=
  let z := (((F.cols.head?.getD []).head?).map Prod.fst).getD 0
  F.cols.all (fun a => decide (a = bar z 2 ∨ a = bar z 1))

def shallow (R : Stack) : Bool := R.all (fun b => b.all (fun e => simple e.2))

theorem actual_keys {R : Stack} (s : shallow R = true) (x : ℕ) : scanKeys x R = menu x (forest R) := by
  refine scan_spec (fun b m e n => ?_) _
  have t := List.all_eq_true.mp (List.all_eq_true.mp s b m) e n
  unfold simple at t
  exact ⟨_,fun a h => of_decide_eq_true (List.all_eq_true.mp t a h)⟩

def openKey (x : ℕ) (b : Column) (R : Stack) (s : List Key) : Bool :=
  let r := priceRow x b
  port r s && (decide (rest r s ≠ []) || decide (pureTop x b (forest R) ≠ some s))

theorem open_spec (x : ℕ) (b : Column) (R : Stack) (s : List Key) :
    openKey x b R s = true ↔ Allowed x b (forest R) s := by
  simp [openKey,Allowed,imp_iff_not_or]
end R5ZSelfPassBT
