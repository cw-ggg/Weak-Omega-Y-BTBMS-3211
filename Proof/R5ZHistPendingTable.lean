import R5ZHistPrefixMain
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

/-- 价段恰为 s，余下每个父严格早于 x。不查纯口和余串是否开放。 -/
def Bill (x : ℕ) (s : List Key) (P : Stack) (c : Column) : Prop :=
  ∃ L, priceRow (x+1+P.length) c = bill x s ++ L ∧ ∀ v ∈ L, v.1 < x

/-- 从连续实位的两侧读 (6.1)，第二式直接用整段后缀。 -/
def Pair (A : Stack) (x : ℕ) (s : List Key) (P R : Stack) : Prop :=
  (∀ g : Port, g.x = x → g.s = s → Protected g A (forest P) (forest P)) ∧
  ∀ j : Port, j.x = x+1+P.length → j.s = s → beta j (forest R) ≤ shift x (1+P.length) (forest P)

/-- 只在初始底体的同层实列作检查。允许末路只有最低回复。 -/
def Table (A : Stack) (D : Forest) (s : List Key) : Prop :=
  ∀ B x P c R, (A ++ B).length = x+1 → D.cols = B ++ (P ++ c::R) →
    Scanned x s P → Bill x s P c → forest (closeLevel (x+1+P.length) c) < forest R →
    Pair (A ++ B) x s P R

/-- 闭合上界用于在首遇退号时排除末路。 -/
def LocalTest (A : Stack) (x : ℕ) (s : List Key) (P : Stack) (c : Column) (R : Stack) : Prop :=
  Scanned x s P → Bill x s P c → Formed (forest P) →
  Sealed (A ++ (P ++ [c])) (shift x (1+P.length) (forest P)) →
  ∀ Y, Sealed (A ++ (P ++ [c])) Y → forest (closeLevel (x+1+P.length) c) ≤ Y →
    Y < forest R → Pair A x s P R

def Law (A : Stack) (D : Forest) (s : List Key) : Prop :=
  ∀ B x P c R, (A ++ B).length = x+1 → D.cols = B ++ (P ++ c::R) →
    LocalTest (A ++ B) x s P c R

theorem Table.law (h : Table A D s) : Law A D s := by
  intro B x P c R pos e run m _ _ _ _ low high
  exact h B x P c R pos e run m (low.trans_lt high)

theorem Bill.raised (u : Bill x s P c) (base : w ≤ x) (er : Early w s) (d : ℕ) :
    Bill (x+d) s (P.map (move w d)) (move w d c) := by
  obtain ⟨L,h,r⟩ := u
  have v := moved_inner d (show w ≤ x+1+P.length by omega) c
  unfold PhysBT.row at v
  have a : shiftVal w d x = x+d := by rw [shiftVal,if_pos base]
  refine ⟨moved w d L,?_,?_⟩
  · rw [List.length_map,show x+d+1+P.length=x+1+P.length+d by omega,v,h]
    have y := moved_bill w d x s
    rw [a,fees,early_fixed _ le_rfl er] at y
    rw [y,moved,List.map_append]
  intro b k
  obtain ⟨u,f,rfl⟩ := List.mem_map.mp k
  exact ((ker_shiftVal_strictMono w d) (r _ f)).trans_eq a

theorem Bill.crown (e : Earlier x b) (k : KeyOK x s) (P : Stack) : Bill x s P (History.crown x b s P) := by
  exact ⟨_,head_relative (by omega) b k.2.2,old_tail e _⟩

end R5Z.HistPending
