import R5ZBTMaterialWindow

/-! 末笔例外保零时仍有统一的移位下界。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZPaste (node_cols)
variable {i j p : ℕ} {a : Column} {E F d : Forest} {bs cs ds : List Column}

abbrev upRight (i : ℕ) (e : ℕ × Forest) := ((shiftVal 1 i e.1)+1,Tree.map Nat.succ (shift 1 i e.2))
abbrev tipRight (i : ℕ) (b : Column) (e : ℕ × Forest) := tip capBT b (shiftVal 1 i e.1,shift 1 i e.2)

theorem cons_eq_le {α : Type} [LinearOrder α] {a b : α} {xs ys : List α} (e : a = b) (l : xs ≤ ys) :
    a::xs ≤ b::ys := by rw [e];exact List.cons_le_cons _ l

theorem bound_col (a : Column) (i : ℕ)
    (t : ∀ e ∈ a, shift 1 (i+1) e.2 ≤ capBT (shift 1 i e.2)) :
    tokens (Tree.mapCol (shiftVal 1 (i+1)) a) ≤ tokens (upCol (Tree.mapCol (shiftVal 1 i) a)) ∧
    ∀ b, tokens (Tree.mapCol (shiftVal 1 (i+1)) a) ≤ tokens (finish (upRight i) (tipRight i b) a) := by
  induction a with
  | nil => exact ⟨le_rfl,fun _ => le_rfl⟩
  | cons e a ih =>
    obtain ⟨z,v⟩ := ih (List.forall_mem_cons.mp t).2
    have h := t _ (.head _)
    have k : shiftVal 1 (i+1) e.1 < shiftVal 1 i e.1 + 1 ∨ shiftVal 1 (i+1) e.1 = shiftVal 1 i e.1 + 1 := by
      simp only [shiftVal];split_ifs <;> omega
    have l : toLex (shiftVal 1 (i+1) e.1,shift 1 (i+1) e.2) ≤ toLex (upRight i e) :=
      Prod.Lex.le_iff.mpr (k.imp_right (fun w => ⟨w,h.trans (cap_le _)⟩))
    constructor
    · rcases l.eq_or_lt with y|y
      · exact cons_eq_le y z
      exact le_of_lt (List.Lex.rel y)
    intro b
    by_cases n : a = []
    · subst a
      apply cons_more
      apply Prod.Lex.le_iff.mpr
      simp only [ofLex_toLex,tipRight,tip]
      split
      · next f =>
        have g : shiftVal 1 i e.1 = 0 := (Prod.mk.inj f.2).1
        exact .inr ⟨by unfold shiftVal at g ⊢;split_ifs at g ⊢ <;> omega,h⟩
      exact k.imp_right (fun w => ⟨w,h⟩)
    rw [finish_cons _ _ _ _ n]
    rcases l.eq_or_lt with y|y
    · exact cons_eq_le y (v b)
    exact le_of_lt (List.Lex.rel y)

theorem bound_cap (a : Column) (i : ℕ)
    (t : ∀ e ∈ a, shift 1 (i+1) e.2 ≤ capBT (shift 1 i e.2)) :
    tokens (Tree.mapCol (shiftVal 1 (i+1)) a) ≤ tokens (capCol capBT (Tree.mapCol (shiftVal 1 i) a)) := by
  have k := (bound_col a i t).2 (Tree.mapCol (shiftVal 1 i) a).dropLast
  rw [capCol,treeMapCol_eq_map (shiftVal 1 i),finish,← List.map_dropLast,List.map_map,List.getLast?_map,
    Option.toList_map,List.map_map]
  rw [treeMapCol_eq_map (shiftVal 1 i),← List.map_dropLast] at k;exact k

theorem column_list (cs : List Column) (i : ℕ)
    (t : ∀ a ∈ cs, ∀ e ∈ a, shift 1 (i+1) e.2 ≤ capBT (shift 1 i e.2)) :
    shift 1 (i+1) (.node cs) ≤ capBT (shift 1 i (.node cs)) := by
  induction cs with
  | nil => exact le_rfl
  | cons a cs ih =>
    rw [ker_shift_node,ker_shift_node,List.map_cons,List.map_cons]
    by_cases n : cs = []
    · subst cs
      rw [List.map_nil,List.map_nil,show ∀ c, capBT (.node [c]) = .node [capCol capBT c] from cap_snoc [],board_le]
      exact cons_more (bound_cap a i (t _ (.head _)))
    rw [cap_cons _ _ (by simp [n]),board_le]
    have b := ih (List.forall_mem_cons.mp t).2
    rw [ker_shift_node,ker_shift_node,← node_cols (capBT _),board_le] at b
    rcases (bound_col a i (t _ (.head _))).1.eq_or_lt with e|e
    · exact cons_eq_le e b
    exact le_of_lt (List.Lex.rel e)

theorem dominate (i : ℕ) (F : Forest) : shift 1 (i+1) F ≤ capBT (shift 1 i F) := by
  induction F using (measure mu).wf.induction with
  | h F ih =>
    obtain ⟨cs⟩ := F
    apply column_list;intro a h e m
    obtain ⟨bs,ds,k⟩ := List.append_of_mem h
    exact ih _ (mu_sub (F:=.node cs) (bs:=bs) k m)
end R5ZBTMaterial
