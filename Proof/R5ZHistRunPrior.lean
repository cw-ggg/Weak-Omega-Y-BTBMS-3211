import R5ZHistRunThrough
/-! 不足新键的实询问直接递归到前一次上取。冻结时点保持原清单，不能改成上一轮末态。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {A B P U : Stack} {a b c : Column} {D G V F : Forest} {s Q : List Key}
    {t u : Patch} {L : Log}

def Returns (A : Stack) (b : Column) (D : Forest) (L : Log) (G : Forest) :=
  ∀ B c F i, Place (A ++ [b]).length G B c F → Exit (A ++ [b] ++ B) c i A.length →
    Needed (A ++ [b] ++ B) c i A.length → Eligible A.length (A ++ [b] ++ B) c i →
    PhysBT.Bound A.length D L (A ++ [b] ++ B) c i F

def Before (A : Stack) (b : Column) (D : Forest) (L : Log) (t : Patch) :=
  ∀ U c J i, Place (receive A b t.fee).length t.read U c J →
    Exit (receive A b t.fee ++ U) c i A.length → due (priceRow (receive A b t.fee ++ U).length c) i < t.fee →
    PhysBT.Bound A.length D L (receive A b t.fee ++ U) c i J

theorem push_due (er : Early A.length s) (P : Stack) (l : due (priceRow (receive A b s ++ U).length c) i < s) :
    due (priceRow (installed A b s P ++ U.map (move (A.length+1) P.length)).length
      (move (A.length+1) P.length c)) i < s := by
  have a : A.length+1 ≤ (receive A b s ++ U).length := by simp [receive]
  have k := moved_inner P.length a c
  unfold PhysBT.row at k
  rw [List.length_append,space_size,List.length_map,Nat.add_right_comm,← List.length_append,k,moved_due]
  exact ((fees_lt _ _ _ _).mpr l).trans_eq (early_fixed _ (Nat.le_succ _) er)

theorem prior (h : Host A b) (current : Current A b u.before) (w : Write A b u)
    (existsPay : FirstPay A.length u.before u.fee) (inside : Within (anchor A.length u) (area A.length u))
    (n : Rows (A.length+1) t.new) (sel : Selection A b u.fee u.kept u.read t.new)
    (early : ∀ e ∈ L, Early A.length e.1) (done : Returns A b D L t.new) : Before A b D L u := by
  intro U c F i v e l
  have f := w.key.1
  have pi := place_space v u.kept
  have len := anchor_len A b u
  change Place (aboard A b u).length _ _ _ _ at pi
  rw [len] at pi
  have gap := push_exit h.sound f u.kept e
  rw [shiftVal,if_neg (by omega)] at gap
  have small := push_due f u.kept l
  obtain ⟨H,loc,le⟩ := selected_place sel v
  let R := U.map (move (A.length+1) u.kept.length)
  let d := move (A.length+1) u.kept.length c
  have eq : A ++ [b] ++ (u.kept ++ [crown A.length b u.fee u.kept] ++ R) = aboard A b u ++ R := by
    simp [aboard,installed]
  have sound := column_sound h.sound (by simpa using n) loc
  have old := done _ _ _ i loc
  rw [eq] at old sound
  have need := mark_needed len (by unfold anchor;omega) inside (w.area_fit current.fit).2 pi sound
    (crown_over f w.key.2.1 small)
  have el : Eligible A.length (aboard A b u ++ R) d i := by
    intro _ j m y
    have pre : A ++ [b] <+: aboard A b u ++ R := ⟨u.kept ++ [crown A.length b u.fee u.kept] ++ R,by simp [aboard,installed]⟩
    rw [PhysBT.read,read_prefix pre] at m y
    exact (gate_clear current.cap existsPay w.read.openGate.1 j m).not_ge (y.le.trans small.le)
  exact strip_space h.sound f le_rfl early (le.trans (old gap need el))

end R5Z.HistRun
