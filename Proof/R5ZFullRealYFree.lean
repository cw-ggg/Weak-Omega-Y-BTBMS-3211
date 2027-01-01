import R5ZFullRealYInherit
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5ZFullRealY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit leaf base add difference)
open R5ZFullWriteY R5ZFullWriteY.Reduced
open OmegaY.Normalization.Scale Table
variable {i j k n : ℕ} {a : Key}

def finishI (j : ℕ) : Allocation :=
  {axis := ⟨blocks (j+1) j ++ [(lo j,[I])],holds j j⟩,total := pre j [I],last := lo j}

def finishD (j : ℕ) : Allocation :=
  {axis := axisAt (j+1),total := pre j [D],last := hi j,rest := [toLex (j,D)],mark := some ⟨lo j,1,1,j+2⟩}

theorem payI (j : ℕ) : lowPay (batch j I) (stageAt j j) (lo j) none = some (finishI j,1) := by
  have l := pre_lt j (show [I] < [K j] from List.cons_lt_cons_iff.mpr (.inl (low_lt _)))
  simp only [lowPay,batch,stageAt,before,if_true,paid_diff _ costI,List.head?_cons,
    Option.bind_eq_bind,Option.bind_some,show exponent I = 0 from rfl,show pureFee I = false from rfl,
    Bool.false_eq_true,if_false,Option.getD_none,min_self,show 0+1 ≠ 0 by decide,
    show 0+1-1 = 0 from rfl,paid_add _ (can_pay _) (top_lt _).le,l]
  simp [save,guard,before,paid_add _ costI ((low_lt j).trans (top_lt j)).le,finishI]

theorem payD (j : ℕ) : lowPay (batch j D) (stageAt j j) (lo j) none = some (pending j j 0,1) := by
  simp only [lowPay,batch,stageAt,before,if_true,paid_diff _ costD,List.head?_cons,
    Option.bind_eq_bind,Option.bind_some,show exponent D = 1 from rfl,show pureFee D = true from rfl,
    Option.getD_none,min_self,Nat.add_zero,Nat.one_ne_zero,if_false,show 1-1 = 0 from rfl,
    paid_add _ (can_pay _) (top_lt _).le,(cheaper j j []).not_gt]
  simp [save,guard,before,paid_add _ (can_pay _) (top_lt _).le,pending,lows_zero,lowAt,K]

theorem freeI (j : ℕ) : visit (batch j I) (stageAt j j) none = some (finishI j) := by
  have h : (stageAt j j).total ≠ (batch j I).target := (paid_lt j costI []).ne
  simp only [visit,h,if_false,Option.map_none,Option.getD_none,show bare (batch j I).q 0 = lo j from rfl,
    payI,Option.bind_eq_bind,Option.bind_some,show List.range 1 = [0] from rfl,List.foldlM_cons]
  simp [positive,finishI,batch]

theorem final_high (j : ℕ) : positive (batch j D) (lo j) 1 (pending j j 0) 0 = some (finishD j) := by
  have l : lo j < hi j := Addr.tip_right _ _ Nat.zero_lt_one
  have t : highEvent 1 (lo j) = hi j := by simp [highEvent,lo,hi,bare]
  have d : difference (pre j [K j]) (pre j [D]) = [D] := by
    rw [diff_pre];simp [difference,K,(top_lt j).ne]
  simp only [positive,batch,pending,lowAt,Nat.add_zero,(cheaper j j []).ne,t,l.not_ge,
    show leaf 1 0 = D from rfl,add_D,pre_step,d,List.head?_cons,Option.bind_eq_bind,Option.bind_some]
  simp [save,guard,l,add_D,pre_step,finishD,axisAt,blocks_step,holds_step,R5ZFullWriteY.bound,
    show exponent D = 1 from rfl,show pureFee D = true from rfl,K]

theorem freeD (j : ℕ) : visit (batch j D) (stageAt j j) none = some (finishD j) := by
  have h : (stageAt j j).total ≠ (batch j D).target := (paid_lt j costD []).ne
  simp only [visit,h,if_false,Option.map_none,Option.getD_none,show bare (batch j D).q 0 = lo j from rfl,
    payD,Option.bind_eq_bind,Option.bind_some,show List.range 1 = [0] from rfl,List.foldlM_cons,final_high]
  rfl

def charges (j : ℕ) (a : Key) : Charges := (pre j [a]).map fun b => toLex (j,b)
def route (j : ℕ) (p : Path) := p ++ [(j+2,axisAt j)]

theorem first_charge (j : ℕ) (a : Key) (h : unit < a) : ∃ x xs, pre j [a] = x::xs ∧ unit < x := by
  cases j with
  | zero => exact ⟨a,[],rfl,h⟩
  | succ j => exact ⟨D,pre j [a],by simp [pre,List.replicate_succ],costD⟩

theorem collect (j : ℕ) (xs : Fees) :
    let cs := xs.map fun b => toLex (j,b)
    let same := fun x : R5ZFullWriteY.Charge => decide ((ofLex x).1 = j)
    cs.dropWhile same = [] ∧ ((cs.takeWhile same).map fun x => (ofLex x).2) = xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp only [List.map_cons,List.dropWhile_cons,List.takeWhile_cons,ofLex_toLex,
      decide_true,if_true,ih.1,ih.2,and_self]

def granted (j : ℕ) (s : Allocation) := {s with grants := s.grants ++ [entry (j+2) s.last]}

theorem group_succ (p : Path) (u k : ℕ) : groups u p (k+1) = nextGroup u p (groups u p k) := rfl

theorem no_more (p : Path) (u k : ℕ) (s : Allocation) : groups u p k [] s = some s := by
  cases k <;> rfl

theorem grouped {p : Path} (h : p.length = j) (v : unit < a) (s : Allocation)
    (e : visit (batch j a) (stageAt j j) none = some s)
    (t : s.total = pre j [a]) (b : secondRow ≠ s.last) :
    allocate (j+2) (route j p) (charges j a) = some (granted j s) := by
  obtain ⟨x,xs,d,c⟩ := first_charge j a v
  have r : (route j p)[j]? = some (j+2,axisAt j) := by
    rw [route,List.getElem?_append_right (by omega),h,Nat.sub_self];rfl
  have l : (route j p).length = j+1 := by simp [route,h]
  have f := sweep (le_refl j) a
  have g : (⟨j+2,j+1,j,j+2,[],x::xs⟩ : Group) = batch j a := by rw [batch,d]
  have cc := collect j xs
  dsimp only at cc
  simp only [allocate,charges,d,List.map_cons,List.length_cons,group_succ,nextGroup,ofLex_toLex,r,
    Option.bind_eq_bind,Option.bind_some,l]
  erw [cc.1,cc.2]
  simp only [Option.bind_eq_bind,Option.bind_some,
    R5ZStableLineY.reduce_base c,g,show (axisAt j).rows = blocks j j from rfl,
    List.foldlM_append,f,List.foldlM_cons,e,List.foldlM_nil,Option.pure_def]
  simp [d,t,guard,b,no_more,granted]
end R5ZFullRealY
