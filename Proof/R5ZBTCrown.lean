import R5ZBTProjection

/-! §5.3、§5.5 的整棵比较。每棵在挂点处先对齐，使列表中的一次插删无需再改号。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS BTBMS.Scan

variable {α : Type} [LinearOrder α]

/-- 第一棵比新冠严格高才压住。平手须保留重数。 -/
def put (z : α) : List α → List α
  | [] => [z]
  | b :: w => if z < b then b :: w else z :: b :: w

def undo (z : α) : List α → List α
  | [] => []
  | b :: w => if z = b then w else b :: w

theorem undo_put (z : α) (w : List α) : undo z (put z w) = w := by
  cases w with
  | nil => simp [put,undo]
  | cons b w => by_cases h : z < b <;> simp [put,undo,h,ne_of_lt]

theorem put_undo (z b : α) (w : List α) (h : z ≤ b) (hw : ∀ t ∈ w, t ≤ b) :
    put z (undo z (b :: w)) = b :: w := by
  rcases h.eq_or_lt with rfl | lt
  · simp only [undo,if_true]
    cases w with
    | nil => rfl
    | cons t w => rw [put,if_neg (not_lt.mpr (hw t List.mem_cons_self))]
  · rw [undo,if_neg lt.ne,put,if_pos lt]

/-- 压住时保留原树，仍严格保存低端的字典序。 -/
theorem put_strict (z : α) : StrictMono (put z) := by
  intro v w h
  cases w with
  | nil => exact absurd h (List.not_lt_nil _)
  | cons b w =>
    cases v with
    | nil =>
      rw [put,put]
      split
      · exact List.cons_lt_cons_iff.mpr (.inl ‹z < b›)
      · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,h⟩)
    | cons a v =>
      have ab : a ≤ b := (List.cons_lt_cons_iff.mp h).elim le_of_lt (fun e => e.1.le)
      by_cases ha : z < a
      · rw [put,if_pos ha,put,if_pos (ha.trans_le ab)]
        exact h
      · rw [put,if_neg ha,put]
        split
        · exact List.cons_lt_cons_iff.mpr (.inl ‹z < b›)
        · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,h⟩)

/-- 对齐的首列、高段、低段，三者均用真实 BT 森林表示。 -/
abbrev Whole := Forest ×ₗ Forest ×ₗ Forest

def whole (k v l : Forest) : Whole := toLex (k,toLex (v,l))

def crown (k v : Forest) : Whole := whole k v Tree.empty

def peek (k : Forest) : List Whole → Forest
  | [] => Tree.empty
  | b :: _ => if (ofLex b).1 = k then (ofLex (ofLex b).2).1 else Tree.empty

/-- (6.3) 的首列条件。 -/
def BelowHead (k : Forest) (w : List Whole) := ∀ b ∈ w, (ofLex b).1 ≤ k

private theorem bottom (A : Forest) : Tree.empty ≤ A := by
  by_cases h : A = Tree.empty
  · exact h.ge
  · exact (Forest.empty_lt h).le

/-- 首列已不越界时，整棵不小于无低段的新冠恰等于同首且高段不小。 -/
theorem crown_le (k v : Forest) (b : Whole) (h : (ofLex b).1 ≤ k) :
    crown k v ≤ b ↔ (ofLex b).1 = k ∧ v ≤ (ofLex (ofLex b).2).1 := by
  rw [Prod.Lex.le_iff,Prod.Lex.le_iff]
  change k < (ofLex b).1 ∨ k = (ofLex b).1 ∧ (v < _ ∨ v = _ ∧ Tree.empty ≤ _) ↔ _
  simp only [not_lt.mpr h,false_or,bottom,and_true,← le_iff_lt_or_eq,eq_comm (a := k)]

theorem peek_put (k v : Forest) (w : List Whole) (h : BelowHead k w) :
    peek k (put (crown k v) w) = max v (peek k w) := by
  cases w with
  | nil =>
    rw [put,peek,peek,max_eq_left (bottom v),if_pos (show (ofLex (crown k v)).1 = k from rfl)]
    rfl
  | cons b w =>
    rw [put]
    split
    · rename_i lt
      obtain ⟨a,d⟩ := (crown_le k v b (h b List.mem_cons_self)).mp lt.le
      rw [peek,if_pos a,max_eq_right d]
    · rename_i le
      rw [peek,if_pos (show (ofLex (crown k v)).1 = k from rfl),max_eq_left]
      · rfl
      · rw [peek]
        split
        · rename_i e
          have u := (Prod.Lex.le_iff.mp (not_lt.mp le)).resolve_left (by
            change ¬ (ofLex b).1 < k; exact not_lt.mpr e.ge)
          exact (Prod.Lex.le_iff.mp u.2).elim le_of_lt (fun z => z.1.le)
        · exact bottom _

private theorem shift_empty (x : ℕ) : shift x 1 Tree.empty = Tree.empty := rfl

private theorem project_empty (x : ℕ) : project x Tree.empty = Tree.empty :=
  project_shift x Tree.empty

/-- 强制时无高正文也要插入一份。 -/
def lowForward (force : Bool) (x : ℕ) (k a : Forest) (w : List Whole) :=
  if force = true ∨ a ≠ Tree.empty then put (crown k (shift x 1 a)) w else w

/-- 低接后匹配首列下的高段不用旧号。此时 project 只缩号。 -/
def lowBack (force : Bool) (x : ℕ) (k : Forest) (w : List Whole) :=
  let a := project x (peek k w)
  (a, if force = true ∨ a ≠ Tree.empty then undo (crown k (shift x 1 a)) w else w)

theorem low_left (force : Bool) (x : ℕ) (k a : Forest) (w : List Whole)
    (h : BelowHead k w) (b : peek k w ≤ shift x 1 a) :
    lowBack force x k (lowForward force x k a w) = (a,w) := by
  unfold lowForward lowBack
  split
  · rename_i yes
    rw [peek_put k _ w h,max_eq_left b,project_shift]
    simp only [yes,if_true,undo_put]
  · rename_i no
    have e : a = Tree.empty := by by_contra ne; exact no (Or.inr ne)
    rw [e,shift_empty] at b
    rw [le_antisymm b (bottom _),project_empty,← e]
    simp [show force ≠ true from fun u => no (Or.inl u)]

/-- 新根含低后文时保留整棵。相等时只撤一份。 -/
theorem low_right (force : Bool) (x : ℕ) (k : Forest) (w : List Whole)
    (h : BelowHead k w) (sorted : w.Pairwise fun u v => v ≤ u)
    (entry : force = true → ∃ b t, w = b :: t ∧ (ofLex b).1 = k)
    (fresh : ∃ a, peek k w = shift x 1 a) :
    let r := lowBack force x k w
    lowForward force x k r.1 r.2 = w := by
  obtain ⟨a,ha⟩ := fresh
  simp only [lowBack,ha,project_shift,lowForward]
  split_ifs with yes
  · have m : ∃ b t, w = b :: t ∧ (ofLex b).1 = k := by
      rcases yes with hf | ne
      · exact entry hf
      · have u : project x (peek k w) ≠ Tree.empty := by rw [ha,project_shift]; exact ne
        cases w with
        | nil => exact absurd (project_empty x) u
        | cons b t =>
          refine ⟨b,t,rfl,?_⟩
          by_contra bad
          rw [peek,if_neg bad,project_empty] at u
          contradiction
    obtain ⟨b,t,rfl,e⟩ := m
    rw [peek,if_pos e] at ha
    exact put_undo _ _ _ ((crown_le _ _ _ (h _ List.mem_cons_self)).mpr ⟨e,ha.ge⟩)
      (List.pairwise_cons.mp sorted).1
  · rfl

theorem peek_mono (k : Forest) {w v : List Whole} (h : w ≤ v) (b : BelowHead k v) :
    peek k w ≤ peek k v := by
  cases w with
  | nil => exact bottom _
  | cons u w =>
    cases v with
    | nil => exact absurd h (not_le.mpr (List.nil_lt_cons _ _))
    | cons r v =>
      have l : u ≤ r := by
        rcases h.eq_or_lt with e | lt
        · exact (List.cons.inj e).1.le
        · exact (List.cons_lt_cons_iff.mp lt).elim le_of_lt (fun e => e.1.le)
      rw [peek,peek]
      split
      · rename_i hu
        have hr := b r List.mem_cons_self
        have z := (Prod.Lex.le_iff.mp l).resolve_left (not_lt.mpr (hr.trans hu.ge))
        rw [if_pos (z.1.symm.trans hu)]
        exact (Prod.Lex.le_iff.mp z.2).elim le_of_lt (fun e => e.1.le)
      · exact bottom _

theorem below_put (k v : Forest) (w : List Whole) (h : BelowHead k w) :
    BelowHead k (put (crown k v) w) := by
  intro b hb
  have m : b ∈ crown k v :: w := by
    cases w with
    | nil => exact hb
    | cons u w =>
      rw [put] at hb
      split at hb
      · exact List.mem_cons_of_mem _ hb
      · exact hb
  rcases List.mem_cons.mp m with rfl | q
  · exact le_rfl
  · exact h b q

theorem low_strict (force : Bool) (x : ℕ) (k : Forest) {a a' : Forest} {w w' : List Whole}
    (h : BelowHead k w) (h' : BelowHead k w') (b : peek k w ≤ shift x 1 a)
    (lt : a < a' ∨ a = a' ∧ w < w') :
    lowForward force x k a w < lowForward force x k a' w' := by
  rcases lt with lt | ⟨rfl,lt⟩
  · have ne : a' ≠ Tree.empty := by intro e; rw [e] at lt; exact (not_lt.mpr (bottom _)) lt
    rw [lowForward,lowForward,if_pos (Or.inr ne)]
    apply lt_of_not_ge
    intro ge
    have m := peek_mono k ge (by split; exact below_put _ _ _ h; exact h)
    rw [peek_put k _ _ h'] at m
    apply (not_le.mpr ((Closure.shift_lt_shift x 1).mpr lt))
    refine (le_max_left _ _).trans (m.trans ?_)
    split
    · rw [peek_put k _ _ h,max_eq_left b]
    · exact b
  · unfold lowForward
    split
    · exact put_strict _ lt
    · exact lt

end R5Z.BT
