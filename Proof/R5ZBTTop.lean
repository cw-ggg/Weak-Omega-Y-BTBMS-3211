import R5ZBTCrown

/-! 最高档一次正移。低端列表按同一挂点对齐。强制而正文为空时另用最低首列。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan

def topKey (k m a : Forest) := if a = Tree.empty then m else k

def topForward (force : Bool) (k m : Forest) (T : Forest → Forest) (a : Forest) (w : List Whole) :=
  if force = true ∨ a ≠ Tree.empty then put (crown (topKey k m a) (T a)) w else w

def topBack (force : Bool) (x : ℕ) (k m : Forest) (T : Forest → Forest) (w : List Whole) :=
  let a := project x (peek k w)
  (a, if force = true ∨ a ≠ Tree.empty then undo (crown (topKey k m a) (T a)) w else w)

private theorem belowTop (k m v : Forest) (w : List Whole) (h : BelowHead k w) (le : m ≤ k) :
    BelowHead k (put (crown m v) w) := by
  intro b hb
  have t : b ∈ crown m v :: w := by
    cases w with
    | nil => exact hb
    | cons c t =>
      rw [put] at hb
      split at hb
      · exact List.mem_cons_of_mem _ hb
      · exact hb
  rcases List.mem_cons.mp t with rfl | hw
  · exact le
  · exact h b hw

private theorem small_put (x : ℕ) (k m : Forest) (w : List Whole) (le : m < k)
    (e : project x (peek k w) = Tree.empty) (v : Forest) :
    project x (peek k (put (crown m v) w)) = Tree.empty := by
  have d : (ofLex (crown m v)).1 ≠ k := le.ne
  cases w with
  | nil => rw [put,peek,if_neg d]; exact project_shift x Tree.empty
  | cons c t =>
    rw [put]
    split
    · exact e
    · rw [peek,if_neg d]; exact project_shift x Tree.empty

/-- (6.4) 在保留段为空时的恢复公式，含被原第一棵压住及最低短首列。 -/
theorem top_read (force : Bool) (x : ℕ) (k m : Forest) (T : Forest → Forest)
    (a : Forest) (w : List Whole) (le : m ≤ k) (h : BelowHead k w) (b : peek k w ≤ shift x 1 a)
    (landing : Landing x a (T a)) :
    project x (peek k (topForward force k m T a w)) = a := by
  have p := (project_le x _ _).mpr b
  have z : a = Tree.empty → project x (peek k w) = Tree.empty := by
    intro e
    rw [e] at p
    by_contra ne
    exact not_lt.mpr p (Forest.empty_lt ne)
  rw [topForward]
  split
  · have u : topKey k m a ≤ k := by unfold topKey; split; exact le; exact le_rfl
    rcases u.eq_or_lt with e | l
    · rw [e,peek_put _ _ _ h,(project_mono x).map_max,landing.cancel,max_eq_left p]
    · have e : a = Tree.empty := by
        by_contra ne; rw [topKey,if_neg ne] at l; exact lt_irrefl _ l
      exact (small_put x _ _ _ l (z e) _).trans e.symm
  · rename_i no
    have e : a = Tree.empty := by by_contra ne; exact no (Or.inr ne)
    exact (z e).trans e.symm

theorem top_left (force : Bool) (x : ℕ) (k m : Forest) (T : Forest → Forest)
    (a : Forest) (w : List Whole) (le : m ≤ k) (h : BelowHead k w) (b : peek k w ≤ shift x 1 a)
    (landing : Landing x a (T a)) :
    topBack force x k m T (topForward force k m T a w) = (a,w) := by
  simp only [topBack,top_read force x k m T a w le h b landing]
  unfold topForward
  split <;> simp only [undo_put]

theorem top_strict (force : Bool) (x : ℕ) (k m : Forest) (T : Forest → Forest)
    {a a' : Forest} {w w' : List Whole} (le : m ≤ k) (h : BelowHead k w) (h' : BelowHead k w')
    (b : peek k w ≤ shift x 1 a) (b' : peek k w' ≤ shift x 1 a')
    (t : Landing x a (T a)) (t' : Landing x a' (T a'))
    (lt : a < a' ∨ a = a' ∧ w < w') :
    topForward force k m T a w < topForward force k m T a' w' := by
  rcases lt with l | ⟨rfl,l⟩
  · apply lt_of_not_ge
    intro ge
    have h₁ : BelowHead k (topForward force k m T a w) := by
      unfold topForward
      split
      · apply belowTop _ _ _ _ h; unfold topKey; split; exact le; exact le_rfl
      · exact h
    have q := project_mono x (peek_mono k ge h₁)
    rw [top_read force x k m T a w le h b t,top_read force x k m T a' w' le h' b' t'] at q
    exact l.not_ge q
  · unfold topForward
    split
    · exact put_strict _ l
    · exact l

/-- 反向以整个高正文被重造的正文从下方覆盖为入口条件。 -/
theorem top_right (force : Bool) (x : ℕ) (k m : Forest) (T : Forest → Forest)
    (w : List Whole) (h : BelowHead k w) (sorted : w.Pairwise fun u v => v ≤ u)
    (entry : force = true → ∃ b t, w = b :: t ∧ m ≤ (ofLex b).1)
    (zero : T Tree.empty = Tree.empty)
    (floor : T (project x (peek k w)) ≤ peek k w) :
    let r := topBack force x k m T w
    topForward force k m T r.1 r.2 = w := by
  simp only [topBack,topForward]
  split_ifs with yes
  · by_cases a : project x (peek k w) = Tree.empty
    · obtain ⟨b,t,rfl,l⟩ := entry (yes.resolve_right (not_not.mpr a))
      apply put_undo _ _ _ _ (List.pairwise_cons.mp sorted).1
      rw [a,zero,topKey,if_pos rfl]
      rcases l.eq_or_lt with e | lt
      · apply (crown_le _ _ b e.ge).mpr
        exact ⟨e.symm,le_of_not_gt (fun y => (Forest.empty_lt (ne_of_lt y)).not_ge y.le)⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl lt)
    · rw [topKey,if_neg a]
      cases w with
      | nil => exact absurd (project_shift x Tree.empty) a
      | cons b t =>
        apply put_undo _ _ _ _ (List.pairwise_cons.mp sorted).1
        apply (crown_le _ _ _ (h b List.mem_cons_self)).mpr
        have e : (ofLex b).1 = k := by
          by_contra n
          rw [peek,if_neg n] at a
          exact absurd (project_shift x Tree.empty) a
        rw [peek,if_pos e] at floor ⊢
        exact ⟨e,floor⟩
  · rfl

end R5Z.BT
