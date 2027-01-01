import R5ZFrontBTWindow

/-! 只在首两列取独立的相对许可材料，允许候选有不同的任意后文。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan R5Z.Phys R5ZFan R5ZSupportBT R5ZFrontBTGate
open R5ZRaisedBT (limitAt limit_clean)
open R5ZStableBT (decodeHead)
open R5WEqualityWindow (term forest earlier)
open R5WReselectReview (Cut)
variable {H d : Forest}

theorem supplied_lt (u : Supplied d) : d < lift (limitAt (mu d+1)) := by
  let a : Cut := ⟨term (mu d+1),earlier _⟩
  have eq : limitAt (mu d+1) = a.val.val := (forest _).symm
  have s : Strong a.val.val := by rw [← eq];exact limit_clean _
  have c := ((strong_raw _).mp s).1
  obtain ⟨x,g⟩ := R5ZBTFirst.best_native u
  have t := best_size u.1;rw [g] at t
  have k := R5ZRaisedBT.bound t;rw [← g,eq] at k
  rw [eq]
  exact lt_of_not_ge fun v => k.not_ge ((primary_lower c u.1 v).trans (best_primary u.1))

theorem take_le {α : Type} [LinearOrder α] {X Y : List α} (l : X ≤ Y) (n : ℕ) :
    X.take n ≤ Y.take n := by
  induction n generalizing X Y with
  | zero => simp
  | succ n ih =>
    cases X with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons a X =>
      cases Y with
      | nil => exact (l.not_gt List.Lex.nil).elim
      | cons b Y =>
        rw [List.take_succ_cons,List.take_succ_cons]
        rcases cons_cases l with lt|⟨rfl,le⟩
        · exact le_of_lt (List.Lex.rel lt)
        exact List.cons_le_cons _ (ih le)

theorem first_supply (s : Shape H) (u : Supplied d) (p : H.cols.take 2 <+: d.cols) :
    decodeHead H < limitAt (mu d+1) := by
  let F := limitAt (mu d+1)
  have lift_eq : lift (decodeHead H) = H := by
    have k := (original s).2.2
    exact (R5ZStableBT.lift_same (y:=decodeHead H)
      (by rw [k];exact R5ZStableBT.stable_iff.mp s.literal)).trans k
  by_contra! bad
  have l : lift F ≤ H := by
    rw [← lift_eq]
    exact bad.eq_or_lt.elim (fun e => le_of_eq (congrArg lift e))
      (fun k => (lift_strict (x:=F) rfl (by rfl) k).le)
  have len : (lift F).cols.length = 2 := (lift_width F (by exact Nat.zero_lt_succ _)).trans rfl
  have small : Tree.node (H.cols.take 2) ≤ d := R5ZPaste.prefix_le p
  have k : Tree.node (H.cols.take 2) < lift F := small.trans_lt (supplied_lt u)
  rw [← R5ZPaste.node_cols (lift F),← R5ZPaste.node_cols H,board_le] at l
  rw [← R5ZPaste.node_cols (lift F),board_lt] at k
  have a := take_le l 2
  rw [board,board,← List.map_take,← List.map_take,List.take_of_length_le len.le] at a
  exact k.not_ge a

theorem supplied_window (s : Shape H) (u : Supplied d) (p : H.cols.take 2 <+: d.cols) : Window H := by
  have a := first_supply s u p
  obtain ⟨F,U,R,e⟩ := first_slot s
  rw [window_iff s,first_test e]
  rw [e,first_lt] at a
  exact ⟨_,a⟩
end R5ZFrontBTWindow
