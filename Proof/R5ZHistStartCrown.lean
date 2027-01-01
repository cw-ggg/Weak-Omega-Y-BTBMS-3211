import R5ZHistLocalEntry
/-! 对完整匹配冠，真实首段的末槽就是本根的一个同出口。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

def KeyOK (x : ℕ) (s : List Key) := Noninc s ∧ two < s ∧ Early x s

theorem menu_ok (m : s ∈ menu x D) : KeyOK x s := by
  unfold menu at m
  split at m
  · exact candidate_ok m
  contradiction

theorem crown_exit (ear : Earlier A.length b) (k : KeyOK A.length s) (P : Stack) :
    let S := A ++ [b] ++ P
    let c := crown A.length b s P
    ∃ i, Exit S c i A.length ∧ due (priceRow S.length c) i = s ∧
      PhysBT.parent (priceRow S.length c) 0 = some A.length := by
  have l : 0 < s.length := List.length_pos_iff.mpr (fun e => List.not_lt_nil _ (e ▸ k.2.1))
  have y : (A ++ [b] ++ P).length = A.length+1+P.length := by simp;omega
  have f : priceRow (A ++ [b] ++ P).length (crown A.length b s P) =
      bill A.length s ++ rest (priceRow A.length b) s := by rw [y,History.crown,head_relative (by omega) _ k.2.2,reply]
  have e : due (priceRow (A ++ [b] ++ P).length (crown A.length b s P)) (s.length-1) = s := by
    rw [f,due,Nat.sub_add_cancel l,cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc k.1]
  refine ⟨s.length-1,?_,e,by rw [f];exact bill_at _ _ _ l⟩
  dsimp only [Exit,PhysBT.row]
  rw [e,f,Nat.sub_add_cancel l,show s.length = (bill A.length s).length from (List.length_map _).symm,
    List.drop_left,PhysBT.read,read_prefix (List.prefix_append _ _)]
  refine ⟨_,bill_at _ _ _ ?_,by simp,.stop,old_tail ear _,rfl⟩
  simp only [bill,List.length_map];omega

theorem first_payment (rows : Rows (x+1) D) (lay : D.cols = P ++ crown x b s P :: R)
    (sc : Scanned x s P) (er : Early x s) : FirstPay x D s := by
  have band : Band x s P := by
    intro B a T e
    have q := lay
    rw [e,List.append_assoc,List.cons_append] at q
    exact high_iff.mpr ⟨(row_at rows q).2,sc _ _ _ e⟩
  rw [show D = forest (P ++ crown x b s P :: R) from cols_inj lay]
  apply first_band band er
  intro a T e
  rw [e,List.cons_append] at lay
  exact (row_at (P := []) rows lay).1

/-- 一个单独的实物上界，右边仍含低段。 -/
def AtGate (x : ℕ) (D : Forest) (P R : Stack) :=
  PhysBT.body (x+1+P.length) R ≤ shift x (1+P.length) D

theorem margin_at (ear : Earlier A.length b) (o : Current A b D) (k : KeyOK A.length s)
    (mar : Margin A b D) (gate : port (priceRow A.length b) s = true)
    (lay : D.cols = P ++ crown A.length b s P :: R) (sc : Scanned A.length s P) : AtGate A.length D P R := by
  obtain ⟨i,e,q,_⟩ := crown_exit ear k P
  have clear := gate_clear o.cap (first_payment o.fit.2 lay sc k.2.2) gate
  have v : Place (A ++ [b]).length D P (crown A.length b s P) (PhysBT.body ((A ++ [b]).length+P.length) R) := by
    rw [← unpack D,lay];exact here _ _ _ _
  have m := mar _ _ _ _ v ⟨e,by rw [q];exact ⟨k.2.1,clear⟩⟩
  rw [show (A ++ [b] ++ P).length-A.length=1+P.length by simp;omega,
    List.length_append,List.length_singleton] at m
  exact m

end R5Z.HistStart
