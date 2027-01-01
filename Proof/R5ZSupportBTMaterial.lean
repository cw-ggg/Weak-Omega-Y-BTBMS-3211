import R5ZFanScan
import R5ZBTHistory

/-! 材料的首个早父截断，允许截到任一层附高。 -/
set_option maxHeartbeats 1400000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {n k : ℕ} {A F G : Forest} {x : Cut}

def old (n : ℕ) (a : Atom) := decide (parent a ≠ ⊥ ∧ parent a < ↑n)

def spanBefore (n : ℕ) (w : List Atom) : ℕ :=
  w.foldr (fun a k => if old n a then 1 else k + 1) 0

def removeBase (n : ℕ) (F : Forest) :=
  (safePrefix F (spanBefore n (gword F))).map (· - n)

def rooted (F : Forest) : Forest := .node ([] :: F.cols)

def material (n : ℕ) (F : Forest) := rooted (removeBase n F)

def shrink (n : ℕ) (w : List Atom) :=
  (w.take (spanBefore n w)).map (GAtom.map (· - n))

theorem word_remove (n : ℕ) (F : Forest) : gword (removeBase n F) = shrink n (gword F) := by
  rw [removeBase,gword_map,gword_eq_map_word (safePrefix _ _),word_safePrefix,List.map_take,
    ← gword_eq_map_word];rfl

private theorem step_span (n : ℕ) (a : Atom) (w : List Atom) :
    spanBefore n (a :: w) = if old n a then 1 else spanBefore n w + 1 := rfl

private theorem split_atom (n : ℕ) (a b : Atom) :
    let down := GAtom.map (· - n) a
    let up := GAtom.map (shiftVal 0 n) b
    if old n a then (a < up ↔ down ≤ b) ∧ a ≠ up
    else (a < up ↔ down < b) ∧ (a = up ↔ down = b) := by
  obtain ⟨i,j,p⟩ := a
  obtain ⟨r,s,q⟩ := b
  let at' := fun (i j : ℕ) (p : WithBot ℕ) => (toLex (i,toLex (j,p)) : Atom)
  have lt (i j r s : ℕ) (p q : WithBot ℕ) : at' i j p < at' r s q ↔
      i < r ∨ i = r ∧ (j < s ∨ j = s ∧ p < q) := by
    rw [Prod.Lex.lt_iff];exact or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.lt_iff)
  have le (i j r s : ℕ) (p q : WithBot ℕ) : at' i j p ≤ at' r s q ↔
      i < r ∨ i = r ∧ (j < s ∨ j = s ∧ p ≤ q) := by
    rw [Prod.Lex.le_iff];exact or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.le_iff)
  have eq (i j r s : ℕ) (p q : WithBot ℕ) : at' i j p = at' r s q ↔
      i = r ∧ j = s ∧ p = q := by simp [at',toLex.injective.eq_iff]
  change (if decide (p ≠ ⊥ ∧ p < ↑n) then
    (at' i j p < at' r s (q.map (shiftVal 0 n)) ↔ at' i j (p.map (·-n)) ≤ at' r s q) ∧
      at' i j p ≠ at' r s (q.map (shiftVal 0 n)) else
    (at' i j p < at' r s (q.map (shiftVal 0 n)) ↔ at' i j (p.map (·-n)) < at' r s q) ∧
    (at' i j p = at' r s (q.map (shiftVal 0 n)) ↔ at' i j (p.map (·-n)) = at' r s q))
  induction p using WithBot.recBotCoe <;> induction q using WithBot.recBotCoe <;>
    simp [lt,le,eq,shiftVal,-WithBot.coe_add,WithBot.coe_lt_coe,WithBot.coe_le_coe,ne_eq]
  split_ifs <;> rename_i a b h <;> first
    | have t : a < n := WithBot.coe_lt_coe.mp h; omega
    | have t : ¬a < n := fun e => h (WithBot.coe_lt_coe.mpr e); omega

private theorem cons_le {α : Type} [LinearOrder α] {a b : α} {w v : List α} :
    a :: w ≤ b :: v ↔ a < b ∨ a = b ∧ w ≤ v := by
  rw [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq];tauto

private theorem shrink_le (n : ℕ) (w v : List Atom) :
    shrink n w ≤ v ↔ w ≤ v.map (GAtom.map (shiftVal 0 n)) := by
  induction w generalizing v with
  | nil => exact iff_of_true (le_of_not_gt (List.not_lt_nil _)) (le_of_not_gt (List.not_lt_nil _))
  | cons a w ih =>
    cases v with
    | nil => simp [shrink,step_span];split <;> simp only [List.take_succ_cons] <;> exact iff_of_false (not_le.mpr (List.nil_lt_cons _ _)) (not_le.mpr (List.nil_lt_cons _ _))
    | cons b v =>
      have z := split_atom n a b
      dsimp only at z
      by_cases h : old n a = true
      · rw [if_pos h] at z
        have e : shrink n (a :: w) = [GAtom.map (· - n) a] := by simp [shrink,step_span,h]
        rw [e,List.map_cons,cons_le,cons_le,z.1]
        simp only [le_of_not_gt (List.not_lt_nil v),and_true,z.2,false_and,or_false,le_iff_lt_or_eq]
      rw [if_neg h] at z
      have e : shrink n (a :: w) = GAtom.map (· - n) a :: shrink n w := by simp [shrink,step_span,h]
      rw [e,List.map_cons,cons_le,cons_le,z.1,z.2,ih]

theorem remove_le : removeBase n F ≤ A ↔ F ≤ shift 0 n A := by
  have eq (U V : Forest) : U ≤ V ↔ gword U ≤ gword V := by
    rw [← not_lt,← not_lt (a:=gword V),gword_lt_iff,Forest.lt_iff_cmp]
  rw [eq,eq F,word_remove,gword_shift,shrink_le]

theorem remove_shift (n : ℕ) (F : Forest) : removeBase n (shift 0 n F) = F := by
  apply le_antisymm (remove_le.mpr le_rfl)
  rw [← not_lt,← shift_lt_shift 0 n,not_lt]
  exact remove_le.mp le_rfl

theorem rooted_le : rooted F ≤ rooted G ↔ F ≤ G := by
  cases F;cases G;rw [rooted,rooted,Tree.cols,Tree.cols,board_le,board,List.map_cons,
    board,List.map_cons,cons_le,or_iff_right (lt_irrefl _),and_iff_right rfl,board_le];rfl

theorem root_tail (h : A.cols.head? = some []) : rooted (.node A.cols.tail) = A := by
  obtain ⟨cs⟩ := A;obtain ⟨_,r⟩ := List.head?_eq_some_iff.mp h;rw [Tree.cols] at r;rw [r];rfl

theorem material_le (h : A.cols.head? = some []) :
    material n F ≤ A ↔ F ≤ shift 0 n (.node A.cols.tail) := by
  rw [material,← remove_le,← rooted_le (F:=removeBase n F) (G:=.node A.cols.tail),root_tail h]

theorem shift_succ (F : Forest) : shift 0 1 F = Tree.map Nat.succ F := by
  rw [shift,show shiftVal 0 1 = Nat.succ by funext p;simp [shiftVal]]

theorem remove_cap (F : Forest) : removeBase 1 (capBT F) = F := by
  apply le_antisymm (remove_le.mpr (by rw [shift_succ];exact cap_le _))
  by_contra! u
  have k := earlier u
  rw [← shift_succ] at k
  exact k.not_ge (remove_le.mp le_rfl)

def primary (d : Forest) := material 1 (.node d.cols.tail)

theorem primary_lift (h : A.cols.head? = some []) : primary (lift A) = A := by
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [primary,lift,Tree.cols,List.tail_cons,id,material,remove_cap,root_tail h]

theorem primary_mono {d e : Forest} (p : DoubleBlock d) (q : DoubleBlock e) (l : d ≤ e) :
    primary d ≤ primary e := by
  rw [primary,primary,material,material,rooted_le,remove_le]
  refine le_trans ?_ (remove_le.mp le_rfl)
  obtain ⟨cs,r⟩ := p.start
  obtain ⟨ds,s⟩ := q.start
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [← id d,← id e,board_le,r,s] at l
  rw [board_le,r,s]
  exact ((cons_cases (show tokens doubleRoot :: board cs ≤ tokens doubleRoot :: board ds from l)).resolve_left
    (lt_irrefl _)).2

theorem primary_lower {d : Forest} (h : R5Global.Ordinary.Clean x) (p : DoubleBlock d)
    (l : lift x.val.val ≤ d) : x.val.val ≤ primary d := by
  exact (primary_lift (head_empty h)).symm.le.trans (primary_mono (lift_block h) p l)
end R5ZSupportBT
