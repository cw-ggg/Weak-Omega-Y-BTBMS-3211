import R5ZBTCrown

/-! 保护门的保留段与试冠。输入已按同一实根分成高段和低段。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan

/-- 一个门的实际末路数据。B 是去最低链的原件，U 是插号并可能末降的结果。
    最小性只在本次需要的截口上要求。 -/
structure Trial (x : ℕ) (A T : Forest) (C : Forest → Forest) (observed : Forest) where
  B : Forest
  U : Forest
  landing : Landing x B U
  extendsBody : U ≤ T
  bounded : T ≤ shift x 1 A
  minimal : B ≤ project x observed → A ≤ C (project x observed)
  upper : project x observed ≤ A → C (project x observed) ≤ A

def send (k : Forest) (P T : Forest → Forest) (A : Forest) (w : List Whole) :=
  if P A = A then (A,w) else (P A, put (crown k (T A)) w)

def pull (x : ℕ) (k : Forest) (C T : Forest → Forest) (D : Forest) (w : List Whole) :=
  let p := C (project x (peek k w))
  if p ≤ D then (D,w) else (p,undo (crown k (T p)) w)

theorem trial_read {x : ℕ} {k A T : Forest} {C : Forest → Forest} {w : List Whole}
    (τ : Trial x A T C (max T (peek k w))) (h : BelowHead k w) (b : peek k w ≤ shift x 1 A) :
    C (project x (peek k (put (crown k T) w))) = A := by
  rw [peek_put k _ w h]
  apply le_antisymm
  · exact τ.upper ((project_le x _ A).mpr (max_le τ.bounded b))
  · apply τ.minimal
    rw [← τ.landing.cancel]
    exact project_mono x (τ.extendsBody.trans (le_max_left _ _))

theorem guard_left (x : ℕ) (k : Forest) (P T C : Forest → Forest) (A : Forest) (w : List Whole)
    (h : BelowHead k w) (b : peek k w ≤ shift x 1 A) (cut : P A ≤ A)
    (upper : project x (peek k w) ≤ A → C (project x (peek k w)) ≤ A)
    (real : P A < A → Nonempty (Trial x A (T A) C (max (T A) (peek k w)))) :
    let r := send k P T A w
    pull x k C T r.1 r.2 = (A,w) := by
  rcases cut.eq_or_lt with e | l
  · simp only [send,e,if_true,pull,if_pos (upper ((project_le _ _ _).mpr b))]
  · obtain ⟨τ⟩ := real l
    simp only [send,if_neg l.ne,pull,trial_read τ h b,if_neg l.not_ge,undo_put]

/-- (6.5) 的夹逼部分。L 是固定段 D 的最低插入，非实际安装许可。 -/
theorem bracket {x : ℕ} {D L V : Forest} {C : Forest → Forest}
    (τ : Trial x D L C V) (low : L ≤ V) (hi : V ≤ shift x 1 D) :
    C (project x V) = D := by
  apply le_antisymm (τ.upper ((project_le _ _ _).mpr hi))
  apply τ.minimal
  rw [← τ.landing.cancel]
  exact project_mono x (τ.extendsBody.trans low)

/-- 用低端固定、完整插号相容和本次首截比较推出同额式。 -/
theorem commute {x : ℕ} {P R C : Forest → Forest} {V L : Forest}
    (τ : Trial x (P (C (project x V))) L C (R V))
    (lo : L ≤ V) (hi : V ≤ shift x 1 (C (project x V)))
    (fixed : R L = L) (sync : R (shift x 1 (C (project x V))) = shift x 1 (P (C (project x V))))
    (cmp : (L ≤ V → R L ≤ R V) ∧ (V ≤ shift x 1 (C (project x V)) → R V ≤ R (shift x 1 (C (project x V))))) :
    C (project x (R V)) = P (C (project x V)) := by
  apply bracket τ
  · rw [← fixed]; exact cmp.1 lo
  · exact (cmp.2 hi).trans sync.le

/-- §5.3 收到的完整首列按同胞序比较。已被压住的冠无需重插。 -/
theorem guard_right (x : ℕ) (k : Forest) (P T C : Forest → Forest) (D : Forest) (w : List Whole)
    (h : BelowHead k w) (sorted : w.Pairwise fun u v => v ≤ u) (fixed : P D = D)
    (zero : C Tree.empty = Tree.empty)
    (R : Forest → Forest)
    (guarded : R (peek k w) ≤ shift x 1 D)
    (closed : project x (R (peek k w)) ≤ D → C (project x (R (peek k w))) ≤ D)
    (same : C (project x (R (peek k w))) = P (C (project x (peek k w))))
    (atGate : let p := C (project x (peek k w)); D < p → P D ≤ P p ∧ T p ≤ peek k w) :
    let r := pull x k C T D w
    send k P T r.1 r.2 = (D,w) := by
  let p := C (project x (peek k w))
  by_cases small : p ≤ D
  · simp only [pull,show C (project x (peek k w)) ≤ D from small,if_true,send,fixed]
  have lt := lt_of_not_ge small
  obtain ⟨a,lower⟩ := atGate lt
  have bound : P p ≤ D := same.ge.trans (closed ((project_le x _ _).mpr guarded))
  have d : P p = D := le_antisymm bound (fixed.ge.trans a)
  have ne : peek k w ≠ Tree.empty := by
    intro bad
    have u : p = Tree.empty := by
      unfold p
      rw [bad,show project x Tree.empty = Tree.empty from project_shift x Tree.empty,zero]
    rw [u] at lt
    exact (Forest.empty_lt lt.ne).not_ge lt.le
  simp only [pull,if_neg (show ¬ C (project x (peek k w)) ≤ D from small),send,
    show P (C (project x (peek k w))) = D from d, if_neg (show D ≠ C (project x (peek k w)) from lt.ne)]
  cases w with
  | nil => exact absurd rfl ne
  | cons b r =>
    have m : (ofLex b).1 = k := by
      by_contra bad
      rw [peek,if_neg bad] at ne
      contradiction
    rw [Prod.mk.injEq]; refine ⟨rfl,?_⟩
    apply put_undo _ _ _ _ (List.pairwise_cons.mp sorted).1
    apply (crown_le _ _ b (h b List.mem_cons_self)).mpr
    refine ⟨m,?_⟩
    exact lower.trans (by rw [peek,if_pos m])


/-- 原件闭合时，较大正文即使去链、末降也高于较小者的插号像。 -/
theorem trial_separate {x : ℕ} {A B T : Forest} {C : Forest → Forest}
    (τ : Trial x B T C (shift x 1 A)) (closed : C A = A) (lt : A < B) :
    shift x 1 A < T := by
  by_contra! e
  have b := τ.minimal (by
    rw [← τ.landing.cancel]
    exact project_mono _ (τ.extendsBody.trans e))
  rw [project_shift,closed] at b
  exact lt.not_ge b

/-- 对齐的高低段上，保护门的严格次序。只需在所比的两份材料上核实合法性。 -/
theorem guard_strict (x : ℕ) (k : Forest) (P T C : Forest → Forest)
    {A B : Forest} {w v : List Whole} (h : BelowHead k w) (h' : BelowHead k v)
    (b : peek k w ≤ shift x 1 A) (closed : C A = A) (cut : P A ≤ A)
    (upper : P A < A → T A ≤ shift x 1 A) (cmp : P A ≤ P B)
    (real : P B < B → Nonempty (Trial x B (T B) C (shift x 1 A)))
    (lt : A < B ∨ A = B ∧ w < v) :
    let l := send k P T A w
    let r := send k P T B v
    l.1 < r.1 ∨ l.1 = r.1 ∧ l.2 < r.2 := by
  rcases lt with a | ⟨rfl,a⟩
  · have fst (D : Forest) (t : List Whole) : (send k P T D t).1 = P D := by
      unfold send
      split
      · exact Eq.symm ‹P D = D›
      · rfl
    dsimp only
    rw [fst,fst]
    rcases cmp.eq_or_lt with eq | l
    · have less := eq.ge.trans_lt (cut.trans_lt a)
      obtain ⟨τ⟩ := real less
      refine Or.inr ⟨eq,?_⟩
      rw [send,send,if_neg less.ne]
      have sep := trial_separate τ closed a
      split
      · apply lt_of_not_ge
        intro ge
        have z := peek_mono k ge h
        rw [peek_put _ _ _ h'] at z
        exact sep.not_ge ((le_max_left _ _).trans (z.trans b))
      · rename_i ne
        apply lt_of_not_ge
        intro ge
        have z := peek_mono k ge (below_put _ _ _ h)
        rw [peek_put _ _ _ h',peek_put _ _ _ h] at z
        exact sep.not_ge ((le_max_left _ _).trans (z.trans (max_le (upper (lt_of_le_of_ne cut ne)) b)))
    · exact Or.inl l
  · unfold send
    split
    · exact Or.inr ⟨rfl,a⟩
    · exact Or.inr ⟨rfl,put_strict _ a⟩

end R5Z.BT
