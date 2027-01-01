import R5ZFeeBoth
/-! 去两裸以后的原生前账和实际欠额。正次欠付的严格界也按同一前缀消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {q r i d j x m : ℕ} {b H h : Addr}
    {M : Sheet α} {C : Cash α} {R : Receipts α} {stop : ℕ → ℕ}
local notation "booked" => book A M C

theorem Anchors.bare_price (s : Anchors A) (o : A.Ordered) (M : Sheet α) (x : ℕ) (u : h.q < 2) :
    M.old A x h = pureFee 0 := by
  rw [Sheet.old]
  cases e : cover A h.q x with
  | none => rfl
  | some f =>
    simp only [Sheet.issue]
    cases y : main A f h with
    | none => rfl
    | some g =>
      obtain ⟨p,t,_⟩ := (main_some.mp y).1
      exact (u.not_ge (s.positive o p.1 t).2).elim

def aboveLimit (M : Sheet α) (A : Table) (q : ℕ) (H : Addr) (a : Letter α) :=
  credit (reduce ((before M A q H).drop 2)) [a]

theorem Anchors.pay_limit (s : Anchors A) (o : A.Ordered) (v : A publicRow 2 q)
    (p : LastPaid A q m H) (M : Sheet α) (a : Letter α) :
    credit (reduce (before M A q H)) [a] = withBare (pureFee 0) (pureFee 0) (aboveLimit M A q H a) := by
  have z := public_lt.trans_le (p.high v)
  obtain ⟨r,i,e⟩ := s.two o v
  have w : before M A q H = pureFee 0 :: pureFee 0 :: (before M A q H).drop 2 := by
    rw [before,front,e]
    simp only [List.filter_cons,decide_eq_true_eq,if_pos (first_lt.trans z),if_pos z,List.map_cons]
    have l : chargedRow M A q ground = pureFee 0 := s.bare_price o M _ (by change 0 < 2;omega)
    have b : chargedRow M A q secondRow = pureFee 0 := s.bare_price o M _ (by change 1 < 2;omega)
    rw [l,b];rfl
  conv => lhs;rw [w]
  rw [reduce,reduce,credit_assoc (by simp [OY.Desc]),credit_assoc (by simp [OY.Desc])];rfl

theorem Anchors.pay_face (s : Anchors A) (o : A.Ordered) (f : First A q d j)
    (k : M.Siblings A) (c : Admissible A M C) (r : Retained booked A) (v : publicAt A q)
    (a : A h q (q+d)) (t : secondRow < h) (u : StrongChild A M.plus) (stop : ℕ → ℕ) :
    face booked A q (q+d) = withBare (pureFee 0) (pureFee 0) (publicDue booked A stop q (q+d)) := by
  have z := s.active o v a t
  have y := (both_second s o f v a t).2
  obtain ⟨_,_,_,b,e⟩ := s.bare o z k c
  have w := e.late (b.2 (s.supplied o z a t).1) (above_sorted r)
  rw [s.bare_price o M _ (show ground.q < 2 from Nat.zero_lt_succ _),
    s.bare_price o M _ (show secondRow.q < 2 from Nat.lt_succ_self _)] at w
  rw [publicDue,StrongChild.ordinary (R:=booked) u s o (.inr z) y];exact w

theorem ExactExit.above (w : ExactExit booked A q d m H) (s : Anchors A) (o : A.Ordered) (f : First A q d j)
    (k : M.Siblings A) (c : Admissible A M C) (r : Retained booked A) (v : publicAt A q)
    (a : A h q (q+d)) (t : secondRow < h) (u : StrongChild A M.plus)
    (p : LastPaid A q m H) (z : 0 < H.deg) (stop : ℕ → ℕ) :
    ∃ b T, (booked).owed q m H = mark m b :: T ∧ publicDue booked A stop q (q+d) < aboveLimit M A q H b := by
  obtain ⟨b,T,e,l⟩ := w.strict
  have q0 := (s.positive o p.paid.1 z).2.trans_lt (Table.lt p.paid.1)
  change face booked A q (q+d) < credit (reduce (before M A q H)) [b] at l
  rw [s.pay_face o f k c r v a t u stop,s.pay_limit o (v.resolve_left q0.ne') p,(bare_strict _ _).lt_iff_lt] at l
  exact ⟨b,T,e,l⟩
end
end R5Z.Fee
