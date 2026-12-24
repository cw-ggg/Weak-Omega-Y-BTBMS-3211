import StackE

/-! Physical §2 letters. Arguments are zero-based. Only the Raw constructors use printed numbers. -/
set_option autoImplicit false
namespace LetterHeight
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

abbrev Label := WithTop Nat
abbrev Letter := WithBot (Nat ×ₗ Label)

def atom (i : Nat) (z : Label) : Letter := ↑(toLex (i,z))

theorem atom_lt {i j : Nat} {z w : Label} : atom i z < atom j w ↔ i < j ∨ i = j ∧ z < w :=
  WithBot.coe_lt_coe.trans Prod.Lex.toLex_lt_toLex

theorem bot_lt (i : Nat) (z : Label) : ⊥ < atom i z := WithBot.bot_lt_coe _

def Legal (u : Nat) (a : Letter) : Prop :=
  WithBot.recBotCoe True (fun p => (ofLex p).2 = ⊤ ∨ (ofLex p).2 < (u : Label)) a

@[simp] theorem legal_bot (u : Nat) : Legal u ⊥ := trivial
@[simp] theorem legal_atom (u i : Nat) (z : Label) : Legal u (atom i z) ↔ z = ⊤ ∨ z < (u : Label) := Iff.rfl

def value (u : Nat) (z : Label) := z.untopD u

def stack (u n : Nat) := List.replicate n (two (u+1) (u+1))

def cols (u : Nat) (a : Letter) : List Column :=
  WithBot.recBotCoe [bare (u+1)] (fun p => stack u (ofLex p).1 ++
    [two (u+1) (value u (ofLex p).2 + 1)]) a

def height (u : Nat) (a : Letter) : Expr :=
  WithBot.recBotCoe (Expr.snoc .nil (bare (u+1))) (fun p =>
    (Expr.ofColumns (stack u (ofLex p).1)).snoc (two (u+1) (value u (ofLex p).2 + 1))) a

@[simp] theorem cols_bot (u : Nat) : cols u ⊥ = [bare (u+1)] := rfl
@[simp] theorem cols_atom (u i : Nat) (z : Label) :
    cols u (atom i z) = stack u i ++ [two (u+1) (value u z + 1)] := rfl

theorem height_as_cols (u : Nat) (a : Letter) : height u a = Expr.ofColumns (cols u a) := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    change height u (atom (ofLex p).1 (ofLex p).2) = Expr.ofColumns (cols u (atom (ofLex p).1 (ofLex p).2))
    rw [cols_atom, Expr.ofColumns, List.foldl_append]; rfl

@[simp] theorem height_cols (u : Nat) (a : Letter) : (height u a).columns = cols u a := by
  rw [height_as_cols, TBMSY.Band.list_columns]

theorem height_ne (u : Nat) (a : Letter) : height u a ≠ .nil := by
  intro e
  have h : cols u a = [] := (height_cols u a).symm.trans (congrArg Expr.columns e)
  cases a using WithBot.recBotCoe with
  | bot => simp at h
  | coe p => change cols u (atom (ofLex p).1 (ofLex p).2) = [] at h; simp at h

theorem star (u i : Nat) : height u (atom i ⊤) = Expr.ofColumns (stack u (i+1)) := by
  rw [height_as_cols, cols_atom, stack, stack, List.replicate_succ']
  rfl

theorem Fn_eq (D : Nat) : WeakE.Fn D = wrap (height 1 (atom D ⊤)) := by rw [star]; rfl

theorem fsF (D : Nat) : Raw.fs WeakE.F D = some (wrap (height 1 (atom D ⊤))) := by
  rw [WeakE.expandF, Fn_eq]

/-- A zero-based cut `c` corresponds to the one-based argument `c+1` of `raise`. -/
def move (c d : Nat) : Letter → Letter := WithBot.map (fun p =>
  toLex ((ofLex p).1, WithTop.map (bump c d) (ofLex p).2))

@[simp] theorem move_atom (c d i : Nat) (z : Label) :
    move c d (atom i z) = atom i (WithTop.map (bump c d) z) := rfl
@[simp] theorem move_bot (c d : Nat) : move c d ⊥ = ⊥ := rfl

theorem move_zero (d i : Nat) : move 0 d (atom i (↑(0 : Nat))) = atom i (↑d) := by
  change atom i (↑(bump 0 d 0)) = _
  rw [bump, if_neg (by omega), Nat.zero_add]

theorem strict_bump (c d : Nat) : StrictMono (bump c d) := by
  intro a b h
  unfold bump
  split_ifs <;> omega

theorem strict_move (c d : Nat) : StrictMono (move c d) := by
  apply StrictMono.withBot_map
  intro a b h
  rw [Prod.Lex.lt_iff] at h
  rw [Prod.Lex.toLex_lt_toLex]
  exact h.imp id (fun t => ⟨t.1, (strict_bump c d).withTop_map t.2⟩)

theorem legal_move {u : Nat} {a : Letter} (h : Legal u a) (c d : Nat) :
    Legal (bump c d u) (move c d a) := by
  cases a using WithBot.recBotCoe with
  | bot => exact trivial
  | coe p =>
    change Legal u (atom (ofLex p).1 (ofLex p).2) at h
    change Legal _ (move c d (atom (ofLex p).1 (ofLex p).2))
    rw [move_atom, legal_atom]
    rw [legal_atom] at h
    exact h.imp (fun e => by rw [e, WithTop.map_top]) (fun t => (strict_bump c d).withTop_map t)

theorem bump_printed (c d x : Nat) : bump (c+1) d (x+1) = bump c d x + 1 := by
  unfold bump
  split_ifs <;> omega

theorem bump_value (c d u : Nat) (z : Label) :
    bump c d (value u z) = value (bump c d u) (WithTop.map (bump c d) z) := by
  cases z using WithTop.recTopCoe <;> rfl

theorem raise_height (c d u : Nat) (a : Letter) :
    raise (c+1) d (height u a) = height (bump c d u) (move c d a) := by
  have ext : ∀ {x y : Expr}, x.columns = y.columns → x = y := by
    intro x y h
    apply (cmp_eq_iff x y).mp
    rw [TBMS.Native.cmp, ← h]
    exact (cmp_eq_iff x x).mpr rfl
  apply ext
  rw [raised_columns, height_cols, height_cols]
  cases a using WithBot.recBotCoe with
  | bot => simp [bare, raiseColumn, raise, bump_printed]
  | coe p =>
    change List.map _ (cols u (atom (ofLex p).1 (ofLex p).2)) = cols _ (move c d (atom (ofLex p).1 (ofLex p).2))
    simp [stack, two, bare, raiseColumn, raise, bump_printed, bump_value]

theorem move_fixed {u : Nat} {a : Letter} (h : Legal u a) (d : Nat) : move u d a = a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe p =>
    let z := (ofLex p).2
    have t : z = ⊤ ∨ z < (u : Label) := h
    have e : WithTop.map (bump u d) z = z := by
      revert t
      cases z using WithTop.recTopCoe with
      | top => intro _; rfl
      | coe x =>
        intro t
        have lt : x < u := WithTop.coe_lt_coe.mp (t.resolve_left WithTop.coe_ne_top)
        rw [WithTop.map_coe, bump, if_pos lt]
    change move u d (atom (ofLex p).1 z) = atom (ofLex p).1 z
    rw [move_atom, e]

theorem align {u : Nat} {a : Letter} (h : Legal u a) (d : Nat) :
    raise (u+1) d (height u a) = height (u+d) a := by
  rw [raise_height, move_fixed h, bump, if_neg (lt_irrefl _)]

private theorem two_cmp (u x y : Nat) : columnCmp (two u x) (two u y) = compare x y := by
  rw [columnCmp, column_comparators]
  simp only [two, bare, Column.entries, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, lexRun, entryCmp, compare_eq_iff_eq.mpr (rfl : u = u),
    (cmp_eq_iff _ _).mpr (rfl : Expr.nil = Expr.nil)]
  cases compare x y <;> rfl

private theorem lt_value {u : Nat} {z w : Label} (h : z = ⊤ ∨ z < (u : Label))
    (lt : z < w) : value u z < value u w := by
  cases z using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top lt).elim
  | coe x =>
    cases w using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_coe.mp (h.resolve_left WithTop.coe_ne_top)
    | coe y => exact WithTop.coe_lt_coe.mp lt

private def runCmp (s t : List Column) := lexRun (s.map columnCmp) t

private theorem run_cons (x y : Column) (s t : List Column) :
    runCmp (x::s) (y::t) = match columnCmp x y with
      | .eq => runCmp s t
      | d => d := by rw [runCmp, List.map_cons, lexRun]; rfl

private theorem atoms_cmp (u i j : Nat) (z w : Label)
    (hz : z = ⊤ ∨ z < (u : Label)) (hw : w = ⊤ ∨ w < (u : Label)) :
    runCmp (cols u (atom i z)) (cols u (atom j w)) = compare (atom i z) (atom j w) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp only [cols_atom, stack, List.replicate_zero, List.nil_append, run_cons, two_cmp]
      rcases lt_trichotomy z w with h | rfl | h
      · rw [Nat.compare_eq_lt.mpr (Nat.succ_lt_succ (lt_value hz h))]
        exact (compare_lt_iff_lt.mpr (atom_lt.mpr (.inr ⟨rfl, h⟩))).symm
      · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]; rfl
      · rw [Nat.compare_eq_gt.mpr (Nat.succ_lt_succ (lt_value hw h))]
        exact (compare_gt_iff_gt.mpr (atom_lt.mpr (.inr ⟨rfl, h⟩))).symm
    | succ j =>
      rw [compare_lt_iff_lt.mpr (atom_lt.mpr (.inl (Nat.succ_pos j)))]
      simp only [cols_atom, stack, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, run_cons, two_cmp]
      rcases hz with rfl | hz
      · rw [show value u ⊤ = u from rfl, compare_eq_iff_eq.mpr rfl]
        cases List.replicate j (two (u+1) (u+1)) <;> rfl
      · have h : value u z < u := lt_value (.inr hz) (hz.trans (WithTop.coe_lt_top _))
        rw [Nat.compare_eq_lt.mpr (Nat.succ_lt_succ h)]
  | succ i ih =>
    cases j with
    | zero =>
      rw [compare_gt_iff_gt.mpr (atom_lt.mpr (.inl (Nat.succ_pos i)))]
      simp only [cols_atom, stack, List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, run_cons, two_cmp]
      rcases hw with rfl | hw
      · rw [show value u ⊤ = u from rfl, compare_eq_iff_eq.mpr rfl]
        cases List.replicate i (two (u+1) (u+1)) <;> rfl
      · have h : value u w < u := lt_value (.inr hw) (hw.trans (WithTop.coe_lt_top _))
        rw [Nat.compare_eq_gt.mpr (Nat.succ_lt_succ h)]
    | succ j =>
      simp only [cols_atom, stack, List.replicate_succ, List.cons_append, run_cons, two_cmp,
        compare_eq_iff_eq.mpr rfl]
      change runCmp (cols u (atom i z)) (cols u (atom j w)) = _
      rw [ih]
      rcases lt_trichotomy (atom i z) (atom j w) with h | h | h
      · rw [compare_lt_iff_lt.mpr h, eq_comm, compare_lt_iff_lt]
        simpa [atom_lt] using h
      · rw [compare_eq_iff_eq.mpr h, eq_comm, compare_eq_iff_eq]
        simp [atom] at h ⊢
        exact h
      · rw [compare_gt_iff_gt.mpr h, eq_comm, compare_gt_iff_gt]
        simpa [atom_lt] using h

private theorem bare_lt (p q : Nat) : columnCmp (bare p) (two p q) = .lt := by
  simp [columnCmp, column_comparators, two, bare, Column.entries, entryCmp, lexRun,
    (cmp_eq_iff _ _).mpr (rfl : Expr.nil = Expr.nil)]

private theorem two_gt (p q : Nat) : columnCmp (two p q) (bare p) = .gt := by
  simp [columnCmp, column_comparators, two, bare, Column.entries, entryCmp, lexRun,
    (cmp_eq_iff _ _).mpr (rfl : Expr.nil = Expr.nil)]

theorem cmp_height {u : Nat} {a b : Letter} (ha : Legal u a) (hb : Legal u b) :
    TBMS.Native.cmp (height u a) (height u b) = compare a b := by
  rw [TBMS.Native.cmp, expr_comparators, height_cols, height_cols]
  change runCmp (cols u a) (cols u b) = _
  cases a using WithBot.recBotCoe with
  | bot =>
    cases b using WithBot.recBotCoe with
    | bot =>
      rw [compare_eq_iff_eq.mpr rfl]
      simpa only [TBMS.Native.cmp, expr_comparators, height_cols, runCmp] using
        (cmp_eq_iff _ _).mpr (rfl : height u ⊥ = height u ⊥)
    | coe p =>
      change runCmp _ (cols u (atom (ofLex p).1 (ofLex p).2)) = _
      rw [compare_lt_iff_lt.mpr (WithBot.bot_lt_coe p)]
      cases (ofLex p).1 <;> simp only [cols_bot, cols_atom, stack, List.replicate_zero,
        List.nil_append, List.replicate_succ, List.cons_append, run_cons, bare_lt]
  | coe p =>
    cases b using WithBot.recBotCoe with
    | bot =>
      change runCmp (cols u (atom (ofLex p).1 (ofLex p).2)) _ = _
      rw [compare_gt_iff_gt.mpr (WithBot.bot_lt_coe p)]
      cases (ofLex p).1 <;> simp only [cols_bot, cols_atom, stack, List.replicate_zero,
        List.nil_append, List.replicate_succ, List.cons_append, run_cons, two_gt]
    | coe q => exact atoms_cmp u (ofLex p).1 (ofLex q).1 (ofLex p).2 (ofLex q).2 ha hb

theorem legal_align {u : Nat} {a : Letter} (ha : Legal u a) (d : Nat) : Legal (u+d) a := by
  have h := legal_move ha u d
  rw [move_fixed ha, bump, if_neg (lt_irrefl _)] at h
  exact h

/-- The exact test in the nonempty branch of `Raw.retain`. -/
theorem cmp_retain {u d : Nat} {a b : Letter} (ha : Legal u a) (hb : Legal (u+d) b) :
    TBMS.Native.cmp (raise (u+1) d (height u a)) (height (u+d) b) = compare a b := by
  rw [align ha, cmp_height (legal_align ha d) hb]

/-- Normalize two arbitrary owners by raising to a common owner. -/
theorem cmp_normalized {u v t : Nat} {a b : Letter} (ha : Legal u a) (hb : Legal v b)
    (hu : u ≤ t) (hv : v ≤ t) :
    TBMS.Native.cmp (raise (u+1) (t-u) (height u a))
      (raise (v+1) (t-v) (height v b)) = compare a b := by
  have ha' := legal_align ha (t-u)
  have hb' := legal_align hb (t-v)
  rw [align ha, align hb]
  rw [Nat.add_sub_of_le hu] at ha' ⊢
  rw [Nat.add_sub_of_le hv] at hb' ⊢
  exact cmp_height ha' hb'

end LetterHeight
