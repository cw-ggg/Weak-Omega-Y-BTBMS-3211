import R5ZHistPrefixOrigin
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem minimumCrown (h : Host A b) (k : KeyOK A.length s) (o : Current A b D)
    (gate : port (priceRow A.length b) s = true)
    (layout : D.cols = P ++ crown A.length b s P :: R) (sc : Scanned A.length s P)
    (min : forest (closeLevel A.length b) ≤ D) :
    forest (closeLevel (A.length+1+P.length) (crown A.length b s P)) ≤ shift A.length (1+P.length) D := by
  have clear := gate_clear o.cap (first_payment o.fit.2 layout sc k.2.2) gate
  have eq : priceRow (A.length+1+P.length) (crown A.length b s P) = reply A.length (priceRow A.length b) s :=
    head_relative (by omega) _ k.2.2
  rw [← show A.length+1+P.length-A.length = 1+P.length by omega]
  apply same_minimum_le (by omega) h.ear k.1 _ clear _ min
  · rw [eq,reply]
    have a : amount (bill A.length s) = s := by rw [amount,keys_bill,nu_of_noninc k.1]
    have u := rest_rebase (priceRow A.length b) (bill A.length s) k.1 a.le
    rw [a] at u;exact u.symm
  rw [eq,reply]
  intro i m
  have t := mark_after_bill k.2.2 _ m
  have len := (mark_spec m).1
  have lt := cutQuery_strictMono (Nat.lt_succ_of_le t) (by rwa [keys_length] :
    i < (keys (bill A.length s ++ rest (priceRow A.length b) s)).length)
  rw [cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc k.1] at lt
  rw [due,keys_append,keys_bill];exact lt

theorem lastFlat (h : Host A b) (k : KeyOK A.length s) (o : Current A b D)
    (d : Draw A.length b s D P R V) (fin : Closes (A ++ [b]) (project A.length V) G)
    (min : forest (closeLevel A.length b) ≤ D)
    (pre : top (A.length+1+P.length) s R <+: U)
    (e : U = [] ∨ U = closeLevel (A.length+1+P.length) (crown A.length b s P)) : G ≤ forest P := by
  apply flat_raw o.closed d _ fin
  apply cut_raw h.ear h.sorted k o.fit.2 d.layout
  apply (forest_prefix (D := forest _) (H := forest U) pre).trans
  rcases e with rfl|rfl
  · exact empty_le_D3 _
  exact minimumCrown h k o d.openGate.1 d.layout d.earlier min
end R5Z.HistPrefix
