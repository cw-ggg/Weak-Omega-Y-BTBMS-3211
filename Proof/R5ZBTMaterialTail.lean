import R5ZBTMaterialPath

/-! 保留至退出挂点的同层后文，证明片内平移与填根保序。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p q i j k r : ℕ} {a : Column} {z c o : ColAddr} {B E F : Forest} {cs ds : List Column}

theorem paint_high (l : p < r) (a : Column) : stays p (paint r p a) = true := by
  cases a with
  | nil => exact decide_eq_true le_rfl
  | cons e t => rw [paint_cons];exact decide_eq_true (show p ≤ e.1+r by omega)

theorem paint_segment (l : p < r) (cs : List Column) : segment p (paintAll r p cs) = paintAll r p cs := by
  simpa [segment] using List.takeWhile_append_of_pos (p:=stays p) (l₁:=paintAll r p cs) (l₂:=[]) (by
    intro a m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m;exact paint_high l _)

theorem rest_segment (t : segment p cs = ds) (l : i ≤ ds.length) :
    segment p (cs.drop i) = ds.drop i := by
  subst ds
  induction i generalizing cs with
  | zero => rfl
  | succ i ih =>
    cases cs with
    | nil => simp [segment] at l
    | cons c cs =>
      simp only [segment,List.takeWhile_cons] at l ⊢
      split at l
      · next g => rw [if_pos g,List.drop_succ_cons,List.drop_succ_cons];exact ih (Nat.le_of_succ_le_succ l)
      simp at l

theorem Frame.follow_eq (f : Frame E z p B) (l : InL E) (m : c ∈ B.colAddrs) :
    segment p (follow E (underCol z c)) = paintAll (z.num 0) p (follow B c) := by
  obtain ⟨a,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  by_cases e : c.path = []
  · obtain ⟨π,i⟩ := c;change π = [] at e;subst π
    have u : i < B.cols.length := (List.getElem?_eq_some_iff.mp (show B.cols[i]? = some a from t)).1
    have g := rest_segment f.2 (i:=i+1) (by rw [paintAll,List.length_map];exact u)
    rw [localSuffix,Tree.cols,List.drop_drop,paintAll,← List.map_drop] at g
    rw [follow,follow,underCol,Nat.add_assoc];exact g
  have eq : (underCol z c).col = c.col := by unfold underCol;split <;> simp_all
  have g : follow E (underCol z c) = paintAll (z.num 0) p (follow B c) := by
    rw [follow,follow,eq,f.deep t e]
    rw [Tree.colAt] at t
    obtain ⟨G,h,_⟩ := Option.bind_eq_some_iff.mp t
    rw [h,Option.map_some,Option.getD_some,Option.getD_some,shift,ker_map_cols,← List.map_drop]
    apply List.map_congr_left
    intro a j
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp j
    rw [List.getElem?_drop] at g
    exact (paint_ne (inside_ne (f.higher l) (c:=⟨c.path,c.col+1+i⟩) (by rw [Tree.colAt,h];exact g) e) _ _).symm
  rw [g,paint_segment f.1]

theorem Frame.raw (f : Frame E z p B) (l : InL E) (m : c ∈ B.colAddrs) :
    R5Z.Phys.raw E (underCol z c) = paint (z.num 0) p (R5Z.Phys.raw B c) := by
  obtain ⟨a,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,R5Z.Phys.raw,f.col t,t,Option.getD_some,Option.getD_some]
  split
  · rfl
  next h => rw [paint_ne (inside_ne (f.higher l) t h)]

theorem paint_order (l : p < r) {a b : Column} (u : tokens a < tokens b) :
    tokens (paint r p a) < tokens (paint r p b) := by
  cases b with
  | nil => exact (List.not_lt_nil _ u).elim
  | cons e t =>
    cases a with
    | nil =>
      rw [paint_nil,paint_cons];apply List.Lex.rel;exact Prod.Lex.lt_iff.mpr (.inl (by dsimp;omega))
    | cons x xs =>
      rw [paint_ne (List.cons_ne_nil _ _),paint_ne (List.cons_ne_nil _ _)]
      have k := (shift_lt_shift 0 r).mpr ((board_lt [x::xs] [e::t]).mpr (List.Lex.rel u))
      rw [ker_shift_node,ker_shift_node,board_lt] at k
      exact (List.cons_lt_cons_iff.mp k).resolve_right (by simp)

theorem painted (l : p < r) (u : board cs < board ds) :
    board (paintAll r p cs) < board (paintAll r p ds) := by
  induction cs generalizing ds with
  | nil => cases ds with
    | nil => exact (lt_irrefl _ u).elim
    | cons => exact List.Lex.nil
  | cons a cs ih =>
    cases ds with
    | nil => exact (List.not_lt_nil _ u).elim
    | cons b ds =>
      rcases List.cons_lt_cons_iff.mp u with h|⟨h,t⟩
      · exact List.Lex.rel (paint_order l h)
      obtain rfl := tokens_inj h
      exact List.Lex.cons (ih t)

theorem raise_order (r : ℕ) {a b : Column} (u : tokens a < tokens b) :
    tokens (raiseCol r a) < tokens (raiseCol r b) := by
  have k := (shift_lt_shift 0 r).mpr ((board_lt [a] [b]).mpr (List.Lex.rel u))
  rw [ker_shift_node,ker_shift_node,board_lt] at k
  exact (List.cons_lt_cons_iff.mp k).resolve_right (by simp)

theorem shift_raise (r i j : ℕ) (a : Column) :
    Tree.mapCol (shiftVal (i+r) j) (raiseCol r a) = raiseCol r (Tree.mapCol (shiftVal i j) a) := by
  unfold raiseCol;rw [treeMapCol_map,treeMapCol_map]
  congr 1;funext x;simp only [Function.comp_apply,push,shiftVal];split_ifs <;> omega

theorem shift_paint (l : p < r) (i j : ℕ) (a : Column) :
    Tree.mapCol (shiftVal (i+r) j) (paint r p a) = paint r p (Tree.mapCol (shiftVal i j) a) := by
  cases a with
  | nil =>
    rw [paint_nil,show Tree.mapCol (shiftVal i j) [] = [] from rfl,paint_nil]
    simp [bare,treeMapCol_eq_map,Tree.empty,Tree.map,Tree.mapCols,shiftVal,show ¬ i+r ≤ p by omega]
  | cons e a =>
    rw [paint_ne (List.cons_ne_nil _ _),paint_ne (by simp [treeMapCol_eq_map]),shift_raise]

theorem shift_segment (p r j : ℕ) (h : p ≤ r) (cs : List Column) :
    segment p (cs.map (Tree.mapCol (shiftVal r j))) = (segment p cs).map (Tree.mapCol (shiftVal r j)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have k : stays p (Tree.mapCol (shiftVal r j) c) = stays p c := by
      cases c with
      | nil => rfl
      | cons e t =>
        change decide (p ≤ shiftVal r j e.1) = decide (p ≤ e.1)
        unfold shiftVal;split;next l => simp [show p ≤ e.1 by omega,show p ≤ e.1+j by omega]
        rfl
    rw [List.map_cons,segment,segment,List.takeWhile_cons,k,List.takeWhile_cons];split
    · rw [List.map_cons];exact congrArg _ ih
    rfl
end R5ZBTMaterial
