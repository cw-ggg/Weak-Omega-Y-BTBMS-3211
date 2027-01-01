import R5ZFullTowerPacketPut
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullTowerPacket
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack below)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableCrownBT (Pad Prune Smaller)
open R5ZStableScanY (plain one charged grade)
open R5ZStableLineBT (count plainBit plain_iff)
open R5ZFullPairRank (pair endSlot row)
open R5ZFullReadY (forestB delta vacuum tower tower_succ batchFee)

/-- 逐层核对独立费用，后缀空时末件为单位。 -/
def checkRows (cs : Stack) : Bool × (ℕ → Bool) :=
  cs.foldr (fun c rest => (false, fun i =>
    if rest.1 then decide (0 < i ∧ c = List.replicate i (pair i) ++ [slot i])
    else decide (c = List.replicate (i+1) (pair i)) && rest.2 (i+1)))
    (true,fun _ => false)

abbrev lines (cs : Stack) := (checkRows cs).2

theorem lines_cons (i : ℕ) (c : Column) (cs : Stack) :
    lines (c::cs) i = if cs.isEmpty then decide (0 < i ∧ c = List.replicate i (pair i) ++ [slot i])
      else decide (c = cap i) && lines cs (i+1) := by
  cases cs <;> rfl

theorem lines_iff (cs : Stack) (i : ℕ) :
    lines cs i = true ↔ ∃ m, 0 < i+m ∧ cs = rows i m := by
  induction cs generalizing i with
  | nil =>
    refine iff_of_false (by exact Bool.false_ne_true) ?_
    rintro ⟨m,_,e⟩;have := congrArg List.length e;rw [rows_length] at this;simp at this
  | cons c cs ih =>
    rw [lines_cons];constructor
    · cases cs with
      | nil =>
        simp only [List.isEmpty_nil,if_true,decide_eq_true_eq]
        rintro ⟨h,rfl⟩;exact ⟨0,h,by rw [rows_zero,row_end h]⟩
      | cons a cs =>
        simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq]
        rintro ⟨rfl,h⟩;obtain ⟨m,_,e⟩ := (ih _).mp h
        exact ⟨m+1,by omega,by rw [rows_succ,e]⟩
    rintro ⟨(_|m),h,e⟩
    · rw [Nat.add_zero] at h;rw [rows_zero,row_end h] at e;cases e
      simp [h]
    rw [rows_succ] at e;obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have t := (ih (i+1)).mpr ⟨m,by omega,rfl⟩
    have f : (rows (i+1) m).isEmpty ≠ true := by
      intro a;have k := rows_length (i+1) m;rw [List.isEmpty_iff.mp a] at k;simp at k
    rw [if_neg f,decide_eq_true rfl,Bool.true_and];exact t

def kind : ℕ × BPacket → Option (ℕ × Bool)
  | (j,.mk [] v) => if v = one then some (j,false) else none
  | (j,.mk [a] v) => if plainBit a ∧ v = Tree.empty then some (j,true) else none
  | _ => none

def feeOf (j : ℕ) (b : Bool) : ℕ × BPacket := (j,if b then delta else single)

theorem kind_iff {f : ℕ × BPacket} {j : ℕ} {b : Bool} : kind f = some (j,b) ↔ f = feeOf j b := by
  constructor
  · unfold kind;split
    · split
      · next h => intro e;cases e;rw [h];rfl
      intro e;contradiction
    · split
      · next h => intro e;cases e;rw [plain_iff.mp h.1,h.2];rfl
      intro e;contradiction
    intro e;contradiction
  rintro rfl;cases b <;> rfl

theorem kind_map (i : ℕ) (cs : Charges) (l : List Bool) :
    cs.map kind = l.map (fun b => some (i,b)) ↔ cs = l.map (feeOf i) := by
  induction l generalizing cs with
  | nil => simp
  | cons b l ih =>
    cases cs with
    | nil => simp
    | cons f cs => simp only [List.map_cons,List.cons.injEq,kind_iff,ih]

end R5ZFullTowerPacket
