import R5ZBTMaterialDominate

/-! 在夹住的公共前缀之后读出实表的同父两裸位置。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZPaste (node_cols)
variable {i j p : ℕ} {a : Column} {E F d : Forest} {bs cs ds : List Column}

def Between (V F : Forest) := capBT V ≤ F ∧ F ≤ Tree.map Nat.succ V

theorem Between.cons (h : Between (.node (a :: cs)) F) (n : cs ≠ []) :
    ∃ ds, F.cols = upCol a :: ds ∧ Between (.node cs) (.node ds) := by
  obtain ⟨ds⟩ := F
  obtain ⟨l,u⟩ := h
  rw [cap_cons _ _ n,board_le] at l
  rw [Tree.map,Tree.mapCols,board_le] at u
  cases ds with
  | nil => exact ((List.nil_lt_cons _ _).not_ge l).elim
  | cons x ds =>
    have v := cons_cases l
    have w := cons_cases u
    have eq := (v.elim le_of_lt (fun z => z.1.le)).antisymm (w.elim le_of_lt (fun z => z.1.le))
    obtain rfl := tokens_inj eq
    refine ⟨_,rfl,?_,?_⟩
    · rw [← node_cols (capBT _),board_le];exact (v.resolve_left (lt_irrefl _)).2
    rw [Tree.map,board_le];exact (w.resolve_left (lt_irrefl _)).2

theorem Between.drop (h : Between E F) (l : i < E.cols.length) : Between (tailAt E i) (tailAt F i) := by
  induction i generalizing E F with
  | zero => rw [tailAt,tailAt,List.drop_zero,List.drop_zero,node_cols,node_cols];exact h
  | succ i ih =>
    obtain ⟨cs⟩ := E
    rw [Tree.cols] at l
    cases cs with
    | nil => simp at l
    | cons c cs =>
      rw [List.length_cons] at l
      obtain ⟨ds,r,u⟩ := h.cons (by intro t;rw [t] at l;simp at l)
      rw [tailAt,tailAt,r,Tree.cols,List.drop_succ_cons,List.drop_succ_cons];exact ih u (Nat.lt_of_succ_lt_succ l)

abbrev doublesAt (F : Forest) (i : ℕ) := (F.cols[i]? = some (upCol doubleRoot))

theorem expose (p : DoubleBlock d) (t : Between E (.node d.cols.tail))
    (e : E.cols[i]? = some doubleRoot) (l : shift 1 i d ≤ tailAt E i) :
    doublesAt d (i+1) ∧ shift 1 (i+1) (.node d.cols.tail) ≤ .node (d.cols.drop (i+2)) := by
  obtain ⟨cs,g⟩ := p.start
  have n : cs ≠ [] := by
    intro v;subst cs
    have y := t.1
    rw [g,List.tail_cons] at y
    obtain ⟨z⟩ := E
    cases z with
    | nil => simp [Tree.cols] at e
    | cons a z =>
      rw [cap_eq,R5ZFan.step,Tree.cols,board_le] at y
      cases z with
      | nil => exact ((List.nil_lt_cons _ _).not_ge y).elim
      | cons x xs => rw [finish_cons _ _ _ _ (by simp)] at y;exact ((List.nil_lt_cons _ _).not_ge y).elim
  obtain ⟨b,k⟩ := List.getElem?_eq_some_iff.mp e
  have j := t.drop b
  rw [tailAt,List.drop_eq_getElem_cons b,k] at l j
  have eq : shift 1 i d = .node (doubleRoot :: (shift 1 i (.node cs)).cols) := by
    rw [← node_cols d,g,ker_shift_node,List.map_cons,double_shift,ker_shift_node];rfl
  rw [eq,board_le] at l
  have v := ((cons_cases l).resolve_left (lt_irrefl _)).2
  have w : E.cols.drop (i+1) ≠ [] := by
    intro z;rw [z,ker_shift_node,Tree.cols] at v
    obtain ⟨a,cs,rfl⟩ := List.exists_cons_of_ne_nil n
    exact ((List.nil_lt_cons _ _).not_ge v).elim
  obtain ⟨ds,u,y⟩ := j.cons w
  rw [tailAt,Tree.cols,Tree.cols,← List.drop_one,List.drop_drop,Nat.add_comm] at u
  have r : shift 1 i (.node cs) ≤ .node (E.cols.drop (i+1)) := by
    rw [← node_cols (shift _ _ _),board_le];exact v
  constructor
  · rw [doublesAt,← List.head?_drop,u];rfl
  rw [← List.drop_drop (j:=i+1) (i:=1),u,List.drop_succ_cons,List.drop_zero]
  conv_lhs => rw [g,List.tail_cons]
  exact (dominate i _).trans ((cap_strict.monotone r).trans y.1)
end R5ZBTMaterial
