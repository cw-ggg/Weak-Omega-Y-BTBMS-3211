import R5ZEvenBTPasses
import R5ZSelfPassBTExec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace R5ZEvenBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT R5ZStableCrownBT
open R5ZSelfPassBT (putMenu takeMenu putFee takeFee openKey open_spec actual_keys shallow)

/-- 空根与唯一公用孩子均未欠，且无首次纯口。 -/
def highest (E : Forest) : Bool :=
  match E.cols with
  | [] :: c :: T => decide (mark (priceRow 0 []) = none ∧ pureTop 0 [] (forest (c::T)) = none ∧
      mark (priceRow 1 c) = none ∧ pureTop 1 c (forest T) = none)
  | _ => false

/-- 全裸分支，正向先处理孩子，再处理空根。逆向按相反的访问次序。 -/
def protect (back : Bool) (E : Forest) : Bool :=
  match E.cols with
  | [] :: c :: T => if back then
      decide (takeMenu 0 [] (c::T) = some (c::T)) && decide (takeMenu 1 c T = some T)
    else decide (putMenu 1 c T = some T) && decide (putMenu 0 [] (c::T) = some (c::T))
  | _ => false

def low (E : Forest) : Bool := E.cols.all (fun c => c.all (fun e => decide (e.2 = Tree.empty)))

def inflate (E : Forest) : Option Forest :=
  if highest E && protect false E && low E then some E else none

def deflate (E : Forest) : Option Forest :=
  if low E && protect true E && highest E then some E else none

theorem bare (n : ℕ) : ∀ c ∈ rows n, ∀ e ∈ c, e.2 = Tree.empty := by
  intro c m e i
  rcases List.mem_cons.mp m with rfl|a
  · exact congrArg Prod.snd (List.mem_replicate.mp i).2
  rw [(List.mem_replicate.mp a).2] at i
  exact congrArg Prod.snd (List.mem_replicate.mp i).2

theorem high_ok (n : ℕ) : highest (table n) = true := by
  have t : pureTop 1 (bar 0 3) (forest (pairs n)) = none := by
    cases n with
    | zero => rfl
    | succ n => exact (by decide +kernel : pureTop 1 (bar 0 3) (forest [bar 1 2]) = none)
  exact decide_eq_true ⟨rfl,no_pure 0 _,unmarked _ _ _,t⟩

theorem low_ok (n : ℕ) : low (table n) = true := by
  apply List.all_eq_true.mpr
  intro c m
  apply List.all_eq_true.mpr
  intro e i
  rcases List.mem_cons.mp m with rfl|a
  · contradiction
  exact decide_eq_true (bare n c a e i)

theorem flat_menu (n : ℕ) : putMenu 0 [] (rows n) = some (rows n) ∧
    takeMenu 0 [] (rows n) = some (rows n) := by
  have sh : shallow (rows n) = true := by
    exact List.all_eq_true.mpr fun c m => List.all_eq_true.mpr fun e i => by rw [bare n c m e i];rfl
  have op : openKey 0 [] (rows n) (fee 3) = true := (open_spec _ _ _ _).mpr (bare_gate 0 _)
  rw [putMenu,takeMenu,actual_keys sh,root_menu]
  change putFee 0 [] (fee 3) (rows n) = _ ∧ takeFee 0 [] (fee 3) (rows n) = _
  constructor
  · simp [putFee,op,no_high]
  have b : bottom 0 (fee 3) (rows n) = bar 0 3 :: pairs n := by rw [bottom,no_high];rfl
  rw [takeFee,op]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,no_high,b,bare_crown,List.head?_cons,
    ne_eq,not_true_eq_false,List.tail_cons,Nat.zero_add,inner_stop]
  rfl

theorem protect_ok (n : ℕ) (back : Bool) : protect back (table n) = true := by
  have sh : shallow (pairs n) = true := by
    exact List.all_eq_true.mpr fun c m => List.all_eq_true.mpr fun e i => by
      rw [bare n c (List.mem_cons_of_mem _ m) e i];rfl
  have a : putMenu 1 (bar 0 3) (pairs n) = some (pairs n) := by
    rw [putMenu,actual_keys sh,tail_menu];rfl
  have b : takeMenu 1 (bar 0 3) (pairs n) = some (pairs n) := by
    rw [takeMenu,actual_keys sh,tail_menu];rfl
  have g := flat_menu n
  unfold rows at g
  cases back <;> simp [protect,rows,Tree.cols,a,b,g]

theorem forward (n : ℕ) : inflate (table n) = some (table n) := by
  rw [inflate,high_ok,protect_ok,low_ok];rfl

theorem backward (n : ℕ) : deflate (table n) = some (table n) := by
  rw [deflate,low_ok,protect_ok,high_ok];rfl

theorem three (n : ℕ) (E : Forest) :
    (inflate (decodeHead (head n)) = some E ↔ Inflate (decodeHead (head n)) E) ∧
    (deflate (table n) = some E ↔ Deflate (table n) E) := by
  rw [inflate_iff,deflate_iff,decoded,forward,backward,Option.some.injEq];simp [eq_comm]

end R5ZEvenBT
