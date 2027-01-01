import R5ZFrontBTWindowThree
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

private theorem key_col_lt {a b : List Slot} (l : (Tree.node [a] : Key) < Tree.node [b])
    (P R : List (List Slot)) : (Tree.node (a::P) : Key) < Tree.node (b::R) := by
  change Tree.cmpCols keyLabelCmp [a] [b] = .lt at l
  change Tree.cmpCols keyLabelCmp (a::P) (b::R) = .lt
  rw [Tree.cmpCols,Tree.cmpCols] at l
  rw [Tree.cmpCols]
  cases k : Tree.cmpCol keyLabelCmp a b <;> rw [k] at l <;> first | rfl | contradiction

private theorem key_eq_head (a : List Slot) (P R : List (List Slot)) :
    (Tree.node (a::P) : Key) < Tree.node (a::R) ↔ (Tree.node P : Key) < Tree.node R := by
  change Tree.cmpCols keyLabelCmp (a::P) (a::R) = .lt ↔ _
  rw [Tree.cmpCols,Tree.cmpCol_self];rfl

/-- 在最低件和正纯件之间的严格下侧，首个非双宿主列至少有两槽。 -/
theorem virtual_slot {h : Key} (lo : floorFee n p ≤ h) (hi : h < pureFee (n+1)) :
    degree h = n ∧ (h.cols[degree h]?.any fun a => decide (2 ≤ a.length)) = true := by
  cases h with
  | node Y =>
    induction n generalizing Y with
    | zero =>
      cases Y with
      | nil => exact (lo.not_gt (by rfl)).elim
      | cons a Y =>
        have ne : a ≠ duo := by
          rintro rfl
          change (Tree.node (duo::Y) : Key) < Tree.node [duo] at hi
          rw [key_eq_head] at hi
          cases Y <;> contradiction
        have len : 2 ≤ a.length := by
          cases a with
          | nil => exact (lo.not_gt (by rfl)).elim
          | cons u a =>
            cases a with
            | cons => simp
            | nil =>
              obtain ⟨q,H⟩ := u
              have l := lo.not_gt
              change ¬ Tree.cmpCols keyLabelCmp ([(q,H)]::Y) [[((true,0),Tree.empty),((false,p),Tree.empty)]] = .lt at l
              change Tree.cmpCols keyLabelCmp ([(q,H)]::Y) [duo] = .lt at hi
              rw [Tree.cmpCols,Tree.cmpCol,Tree.cmpCol] at l
              rw [duo,Tree.cmpCols,Tree.cmpCol,Tree.cmpCol] at hi
              cases e : (keyLabelCmp q (true,0)).then (Tree.cmp keyLabelCmp H Tree.empty) <;>
                rw [e] at l hi <;> first | exact (l rfl).elim | contradiction
        simp [degree,Tree.cols,ne,len]
    | succ n ih =>
      rw [floorFee,List.replicate_succ,List.cons_append] at lo
      rw [pureFee,List.replicate_succ] at hi
      cases Y with
      | nil => exact (lo.not_gt (by rfl)).elim
      | cons a Y =>
        rcases lt_trichotomy (Tree.node [a] : Key) (Tree.node [duo]) with l|e|l
        · exact (lo.not_gt (key_col_lt l _ _)).elim
        · obtain rfl := (List.cons.inj (Tree.node.inj e)).1
          obtain ⟨k,t⟩ := ih Y (not_lt.mp fun u => lo.not_gt ((key_eq_head _ _ _).mpr u)) ((key_eq_head _ _ _).mp hi)
          rw [degree,Tree.cols,List.takeWhile_cons,if_pos (by simp),List.length_cons]
          exact ⟨congrArg Nat.succ k,t⟩
        exact (hi.not_gt (key_col_lt l _ _)).elim

/-- 任意实际触发的槽，按程序原定义计费。虚拟上端使用归约后的前额。 -/
theorem test_fee {r : Row Key} {h : Key} (hit : (g.gate m).test r (fee p h) = true) :
    let W := amount (r ++ [(p,h)])
    W = g.s ∨ (h.cols[degree h]?.any fun a => decide (2 ≤ a.length)) = true ∧
      nu (W.dropLast ++ [pureFee (degree h+1)]) = g.s := by
  obtain ⟨_,win,l,u⟩ := Gate.at_slot.mp hit
  change Window (amount r) g.front g.lo g.upper at win
  change g.lo ≤ h at l
  change h ≤ g.upper at u
  dsimp only
  rw [amount_append]
  change OY.credit (amount r) [h] = g.s ∨ _
  rcases u.eq_or_lt with rfl|lt
  · exact .inl win.right
  rw [Port.lo,floorLast] at l
  split at l
  · rename_i pure
    obtain ⟨ne,e⟩ := of_decide_eq_true pure
    change g.upper = pureFee (degree g.upper) at e
    change floorFee (degree g.upper - 1) g.x ≤ h at l
    generalize degree g.upper = d at e l
    cases d with
    | zero => exact (ne e).elim
    | succ d =>
      obtain ⟨deg,virt⟩ := virtual_slot l (lt.trans_eq e)
      refine .inr ⟨virt,?_⟩
      change nu ((OY.credit (amount r) [h]).dropLast ++ [pureFee (degree h+1)]) = g.s
      change degree h = d at deg
      rw [deg,← e]
      change _ = g.front ++ [g.upper]
      rw [← win.right]
      have k := OY.credit_assoc (show OY.Desc (amount r) from nu_noninc _) [h] [g.upper]
      rw [show OY.credit [h] [g.upper] = [g.upper] by rw [OY.credit,if_pos lt]] at k
      rw [← k,amount,← nu_credit,← nu_credit]
      rw [← nu_append_nu (keys r ++ [h])]
      simp only [add_eq (keys r) h,add]
      generalize ((nu (keys r)).reverse.dropWhile _).reverse = Z
      rw [show (Z ++ [h]).dropLast = Z by simp]
      rw [nu_credit,nu_credit,nu_credit,OY.credit_assoc (show OY.Desc (nu Z) from nu_noninc Z),show OY.credit [h] [g.upper] = [g.upper] by rw [OY.credit,if_pos lt]]
  exact (lt.not_ge l).elim
end R5ZFrontProtect
