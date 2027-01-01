import R5ZBTStrip

/-! §5.5 的低接三值选择，及在第一父为新冠时保护入口不变的计算。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan

/-- 指定第一非早件以后的同父余词，R 表示还要转向更早的父。 -/
def afterFloor (d : ℕ) (R : Bool) : List Key → Option Bool
  | [] => some R
  | a :: tail =>
    if positivePure a && tail.isEmpty then some true
    else if d = 0 ∨ pureFee d ≤ a then none
    else
      let pending := if positivePure a then tail else a :: tail
      some (R || decide (pending ≠ [Tree.empty]))

def grade (c : Row Key) := if c.isEmpty then two else amount c

def firstDue (c : Row Key) := (mark c).map (due c)

def lowDecision (q : Row Key) (p : ℕ) (U : List Key) (R : Bool) : Option Bool :=
  match U.dropWhile (early p) with
  | b :: v => if b = floorFee (degree b) p then afterFloor (degree b) R v else none
  | [] =>
    let h := U.getLast?.getD Tree.empty
    if h = pureFee (degree h) then none
    else if firstDue q = some U then some R
    else if grade q < U then some false
    else if two < U ∧ port q U = true then some R
    else none

def lowGate (c q : Row Key) : Option Bool :=
  match c with
  | [] => none
  | (p,a) :: t =>
    if a = Tree.empty then none else
    let U := a :: keys (t.takeWhile fun x => x.1 == p)
    let R := decide (U.length < c.length)
    lowDecision q p U R

theorem no_low_bare (p : ℕ) (c q : Row Key) : lowGate ((p,Tree.empty) :: c) q = none := by
  simp [lowGate]

theorem low_floor_end (d : ℕ) (R : Bool) : afterFloor d R [] = some R := rfl

theorem low_floor_pure (d : ℕ) (R : Bool) (h : Key) (hp : positivePure h = true) :
    afterFloor d R [h] = some true := by simp [afterFloor,hp]

/-- 当前列的第一笔为正，添在前面的裸费会被这一笔吸收。 -/
theorem absorb_bare (h : Key) (v : List Key) (pos : Tree.empty < h) :
    nu (Tree.empty :: h :: v) = nu (h :: v) := by
  have e : nu [Tree.empty,h] = nu [h] := by
    change nuStep [Tree.empty] h = [h]
    simp [nuStep,pos]
  change nu ([Tree.empty,h] ++ v) = nu ([h] ++ v)
  rw [← nu_append_nu,e,nu_append_nu]

theorem due_bare (p q i : ℕ) (h : Key) (r : Row Key) (pos : Tree.empty < h) :
    due ((p,Tree.empty) :: (q,h) :: r) (i+1) = due ((q,h) :: r) i := by
  simp [due,cutQuery,keys,absorb_bare _ _ pos]

theorem mark_bare (p q : ℕ) (h : Key) (r : Row Key) (pos : Tree.empty < h) :
    mark ((p,Tree.empty) :: (q,h) :: r) = (mark ((q,h) :: r)).map Nat.succ := by
  let c := (q,h) :: r
  let d := (p,Tree.empty) :: c
  have z : unpaid d 0 = false := by
    change fine p [Tree.empty] = false
    apply no_fine
    intro t m
    exact ⟨Tree.empty,List.mem_singleton.mp m⟩
  have succ : unpaid d ∘ Nat.succ = unpaid c := by
    funext i
    have eq := due_bare p q i h r pos
    unfold due at eq
    simp only [Function.comp_apply,unpaid,show d = (p,Tree.empty) :: c from rfl,
      List.getElem?_cons_succ]
    change cutQuery (keys ((p,Tree.empty) :: c)) (i.succ+1) = cutQuery (keys c) (i+1) at eq
    rw [eq]
  change (List.range (c.length+1)).find? (unpaid d) = ((List.range c.length).find? (unpaid c)).map Nat.succ
  simp only [List.range_succ_eq_map,List.find?_cons,z,List.find?_map,succ]

theorem firstDue_bare (p q : ℕ) (h : Key) (r : Row Key) (pos : Tree.empty < h) :
    firstDue ((p,Tree.empty) :: (q,h) :: r) = firstDue ((q,h) :: r) := by
  rw [firstDue,firstDue,mark_bare _ _ _ _ pos]
  cases mark ((q,h) :: r) with
  | none => rfl
  | some i => exact congrArg some (due_bare _ _ i _ _ pos)

theorem decision_bare (x p q : ℕ) (h : Key) (r : Row Key) (pos : Tree.empty < h)
    (U : List Key) (hu : Noninc U) (R : Bool) :
    lowDecision ((x,Tree.empty) :: (q,h) :: r) p U R = lowDecision ((q,h) :: r) p U R := by
  let c := (q,h) :: r
  let d := (x,Tree.empty) :: c
  have a : grade d = grade c := by
    change nu (Tree.empty :: h :: keys r) = nu (h :: keys r)
    exact absorb_bare _ _ pos
  have u : [Tree.empty] < cutQuery (keys c) 1 := by
    exact List.cons_lt_cons_iff.mpr (Or.inl pos)
  have z : R5Z.BT.pos c [Tree.empty] = 0 := by
    apply cursor_unique (by simp [Noninc]) (Nat.zero_le _)
    · exact not_lt.mp (List.not_lt_nil _)
    · exact fun _ => u
  have e : rest d [Tree.empty] = rest c [Tree.empty] := by
    have t := pos_amount ([(x,Tree.empty)] : Row Key) c
    change R5Z.BT.pos d [Tree.empty] = 1 at t
    rw [rest,rest,t,z]; rfl
  have t : (two < U ∧ port d U = true) ↔ (two < U ∧ port c U = true) := by
    apply and_congr_right
    intro hU
    have b : ([Tree.empty] : List Key) < two := by
      exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,List.nil_lt_cons _ _⟩)
    rw [port_match c d (by simp [Noninc]) hu (b.trans hU) e]
  have same : firstDue d = firstDue c := firstDue_bare _ _ _ _ pos
  change lowDecision d _ _ _ = lowDecision c _ _ _
  simp only [lowDecision,same,a,t]


theorem drop_early {x p : ℕ} {U : List Key} (a : Early x U) (l : x ≤ p) :
    U.dropWhile (early p) = [] := by
  induction U with
  | nil => rfl
  | cons k u ih =>
    obtain ⟨H,rfl⟩ := a k List.mem_cons_self
    have e : early p (relKey x H) = true := decide_eq_true (Closure.kappa_fix _ _ _ _ l _)
    rw [List.dropWhile_cons,if_pos e]
    exact ih fun t m => a t (List.mem_cons_of_mem _ m)

/-- 低接逆向提出的第一父由 x+1 缩回 x，全早价分支的判定和强制标志不变。 -/
theorem decision_shift {x q : ℕ} {H : Forest} {r : Column} (pos : Tree.empty < relKey x H)
    {U : List Key} (hu : Noninc U) (a : Early x U) (R : Bool) :
    lowDecision (priceRow (x+1) (lowColumn x ((q,H) :: r))) (x+1) U R =
      lowDecision (priceRow x ((q,H) :: r)) x U R := by
  have e : priceRow (x+1) (lowColumn x ((q,H) :: r)) =
      (x,Tree.empty) :: priceRow x ((q,H) :: r) := by
    have v := remount (Nat.le_succ x) (earlyKeys x ((q,H) :: r))
    exact congrArg (List.cons (x,Tree.empty)) v
  rw [e]
  change lowDecision ((x,Tree.empty) :: (q,relKey x H) :: priceRow x r) _ _ _ = _
  rw [decision_bare _ _ _ _ _ pos U hu R]
  simp only [lowDecision,drop_early a (Nat.le_succ x),drop_early a le_rfl]
  rfl

end R5Z.BT
