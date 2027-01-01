import R5ZHistStartTotal
/-! 三裸与四裸的实表，作为确有真增长的入口检验。 -/
set_option autoImplicit false
namespace R5Z.HistStart.Bare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

def bar (x n : ℕ) : Column := List.replicate n (x,Tree.empty)
def fee (n : ℕ) : List Key := List.replicate n Tree.empty
def start := forest [bar 0 3,bar 1 4]
def raised := forest [bar 0 4]
def raw := forest [bar 1 4]

theorem line (x n : ℕ) : Line (x+1) (bar x (n+1)) := by
  refine ⟨by simp [bar],?_,?_,?_⟩
  · intro v m;rw [(List.mem_replicate.mp m).2];exact Nat.lt_succ_self _
  · simp only [bar,priceRow,tokens,List.map_replicate,Noninc,List.pairwise_replicate];exact .inr le_rfl
  intro v m;rw [(List.mem_replicate.mp m).2];exact fit_empty _

theorem mark3 : mark (priceRow 1 (bar 0 3)) = none := by rfl
theorem mark4 : mark (priceRow 2 (bar 1 4)) = none := by rfl
theorem mark4' : mark (priceRow 1 (bar 0 4)) = none := by rfl

theorem billed : firstBill 0 (bar 0 3) = fee 3 := by rfl

theorem port3 : Allowed 0 [] start (fee 3) := by
  constructor
  · rw [port,if_neg (by simp [hit,priceRow,cutQuery,keys,fee,nu])];simp [BT.g,rest,priceRow]
  intro _;have e : pureTop 0 [] start = none := by rfl
  rw [e];simp

theorem bill_eq (x n : ℕ) : firstBill x (bar x n) = fee n := by
  have e : (priceRow (x+1) (bar x n)).takeWhile (fun b => b.1 == x) = priceRow (x+1) (bar x n) := by
    simp only [priceRow,bar,List.map_replicate]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.takeWhile_cons,if_pos (by simp),ih]
  rw [firstBill,e];simp [keys,priceRow,bar,fee];exact .inr rfl

theorem same_charge (x n : ℕ) : charge x (priceRow (x+1) (bar x (n+1))) = fee (n+1) := by
  change nu (firstBill x (bar x (n+1))) = _
  rw [nu_of_noninc (first_sorted (line x n).ord),bill_eq]

theorem gt (n : ℕ) : fee n < fee (n+1) := by
  induction n with
  | zero => exact List.nil_lt_cons _ _
  | succ n ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

theorem draw : Draw 0 [] (fee 3) start [] [bar 1 4] raw := by
  have off : test 0 (fee 3) 1 (bar 0 3) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,same_charge]
    have h : PhysBT.parent (priceRow 1 (bar 0 3)) 0 = some 0 := rfl
    simp [h]
  have on : test 1 (fee 3) 2 (bar 1 4) = true := test_spec.mpr (.inr (by rw [same_charge];exact gt _))
  have e : top 0 (fee 3) start.cols = [] := by
    simp [start,forest,Tree.cols,top,spanHigh,off]
  refine ⟨port3,e.symm,?_,?_⟩
  · have a : Early 0 (fee 3) := by intro v m;rw [(List.mem_replicate.mp m).2];exact ⟨Tree.empty,rfl⟩
    have z : History.crown 0 [] (fee 3) [] = bar 0 3 := by
      apply (price_eq 1 _ _).mp
      rw [History.crown,List.length_nil,Nat.add_zero,head_relative (by omega) _ a,reply]
      simp [rest,priceRow,bill,fee,bar,tokens];rfl
    rw [bottom,e,z];rfl
  rw [List.length_nil,shift_zero];simp [top,spanHigh,on,raw,forest,Tree.cols]

end R5Z.HistStart.Bare
