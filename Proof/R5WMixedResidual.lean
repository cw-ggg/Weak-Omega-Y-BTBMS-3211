import R5WMixed

/-! Exact interpretation of the open key, including comparisons between
records of different shapes and tickets with a different first parent. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WMixed
open R5WCode R5WInternal R5WPool R5WBranches R5WHistory
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i : Nat}

def label (x : Bool × Nat) := if x.1 then x.2+1 else 0

def frozen (E : Forest) (a : ColAddr) : Forest := (paid E a).map label

theorem frozen_eq (E : Forest) (a : ColAddr) : frozen E a =
    (residual E a (cursor (actualKeys E a) one)).map (freeze (a.num 0)) := by
  rw [frozen,paid,blockKey,relKey_eq_map,map_map_D7]
  have h : label ∘ relLabel (a.num 0) = freeze (a.num 0) := by
    funext j
    simp only [Function.comp_apply,relLabel]
    split <;> simp only [label,freeze,Bool.false_eq_true,if_false,if_true] <;> omega
  rw [h]

theorem cut_eq (v : Context E π p F) (hi : i < F.cols.length) :
    cut (here F p i) F.cols[i] = F.cols[i].drop (cursor (actualKeys E ⟨π,i⟩) one) := by
  rw [actualKeys,v.current (List.getElem?_eq_getElem hi),Option.getD_some]
  cases e : F.cols[i] with
  | nil => simp [cut]
  | cons z c =>
    obtain ⟨x,Y⟩ := z
    have b := (kinds p hi e).1
    rw [List.map_cons,one,cursor,cut]
    by_cases h : Y = Tree.empty
    · subst Y
      rw [if_pos (b.mpr rfl)]
      simp [relKey,Tree.empty,Tree.map,Tree.mapCols,cursor_nil_right]
    have g : (↑(Tree.empty : Key) : WithTop Key) < ↑(relKey (ColAddr.num 0 ⟨π,i⟩) Y) :=
      WithTop.coe_lt_coe.mpr (relKey_empty_lt (a := 0) (Forest.empty_lt h))
    have n : ¬Bare StdM (here F p i) := fun t => h (by cases Y;exact congrArg Tree.node (b.mp t))
    rw [if_neg n,if_neg g.not_gt,if_neg g.ne',cursor_nil_right,List.drop_zero]

theorem text_frozen (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) :
    text (here F p i) = pad (enc (frozen E ⟨π,i⟩)).columns := by
  have atI : (R5KRank.rows E ⟨π,i⟩)[i]? = some F.cols[i] := by
    rw [R5KRank.rows,List.getElem?_take_of_lt (row_stop src (mem v hi)),v.atF]
    exact List.getElem?_eq_getElem hi
  rw [text_eq src v hi,frozen_eq,residual,rtF_G5,Tree.cols,List.getD_eq_getElem?_getD,atI,
    Option.getD_some,cut_eq v hi,v.number]

theorem before_frozen {m : Nat} (D : Decoder m) {E' F' : Forest} {ρ : Route} {q : Line} {j : Nat}
    (src : InL E) (v : Context E π p F) (hi : i < F.cols.length)
    (src' : InL E') (w : Context E' ρ q F') (hj : j < F'.cols.length) :
    Before StdM D (here F p i) (here F' q j) ↔ frozen E ⟨π,i⟩ < frozen E' ⟨ρ,j⟩ := by
  refine (before_std D _ _ _ _ _ _ (by rw [length];exact hj)).trans ?_
  rw [text_frozen src v hi,text_frozen src' w hj,pad_lt_iff]
end
end R5WMixed
