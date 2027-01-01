import BTBMS.Plan.U2

/-! §5.2 的旧号上取。在原版紧凑词上找第一笔旧父，截在这一原子之后。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS BTBMS.Scan

abbrev Atom := GAtom ℕ

def parent (a : Atom) : WithBot ℕ := (ofLex (ofLex a).2).2

def lower (x p : ℕ) := if x < p then p - 1 else p

def width (x : ℕ) (l : List Atom) : ℕ :=
  l.foldr (fun a n => if parent a = ↑x then 1 else n + 1) 0

private theorem width_cons (x : ℕ) (a : Atom) (l : List Atom) :
    width x (a :: l) = if parent a = ↑x then 1 else width x l + 1 := rfl

/-- 下降改号后，旧号处和原来的新根号都取 x。截到原子即使末槽为裸。 -/
def project (x : ℕ) (V : Forest) : Forest :=
  (safePrefix V (width x (gword V))).map (lower x)

def projectWord (x : ℕ) (v : List Atom) :=
  (v.take (width x v)).map (GAtom.map (lower x))

theorem project_word (x : ℕ) (V : Forest) : gword (project x V) = projectWord x (gword V) := by
  rw [project,gword_map,gword_eq_map_word (safePrefix _ _),word_safePrefix,List.map_take,
    ← gword_eq_map_word]
  rfl

private theorem atom_lt (i j k l : ℕ) (p q : WithBot ℕ) :
    (toLex (i,toLex (j,p)) : Atom) < toLex (k,toLex (l,q)) ↔
    i < k ∨ i = k ∧ (j < l ∨ j = l ∧ p < q) := by
  rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.lt_iff)

private theorem atom_le (i j k l : ℕ) (p q : WithBot ℕ) :
    (toLex (i,toLex (j,p)) : Atom) ≤ toLex (k,toLex (l,q)) ↔
    i < k ∨ i = k ∧ (j < l ∨ j = l ∧ p ≤ q) := by
  rw [Prod.Lex.le_iff]
  exact or_congr Iff.rfl (and_congr Iff.rfl Prod.Lex.le_iff)

private theorem atom_hit (x : ℕ) (a b : Atom) (h : parent a = ↑x) :
    a < GAtom.map (shiftVal x 1) b ↔ GAtom.map (lower x) a ≤ b := by
  obtain ⟨i,j,p⟩ := a
  obtain ⟨l,k,q⟩ := b
  change p = ↑x at h
  subst p
  have hk := atom_lt i j l k (↑x) (q.map (shiftVal x 1))
  refine hk.trans (Iff.trans ?_ (atom_le i j l k ((↑x : WithBot ℕ).map (lower x)) q).symm)
  induction q using WithBot.recBotCoe with
  | bot => simp
  | coe q =>
    simp [lower,shiftVal]
    refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_)))
    refine (WithBot.coe_lt_coe (a := x) (b := shiftVal x 1 q)).trans ?_
    unfold shiftVal
    split <;> omega

private theorem atom_sep (x : ℕ) (a b : Atom) (h : parent a ≠ ↑x) :
    (a < GAtom.map (shiftVal x 1) b ↔ GAtom.map (lower x) a < b) ∧
    (a = GAtom.map (shiftVal x 1) b ↔ GAtom.map (lower x) a = b) := by
  obtain ⟨i,j,p⟩ := a
  obtain ⟨l,k,q⟩ := b
  change p ≠ ↑x at h
  constructor
  · refine (atom_lt i j l k p (q.map (shiftVal x 1))).trans (Iff.trans ?_
      (atom_lt i j l k (p.map (lower x)) q).symm)
    induction p using WithBot.recBotCoe <;> induction q using WithBot.recBotCoe <;>
      simp [lower,shiftVal] at *
    rename_i p q
    have ne : p ≠ x := by intro e; subst p; exact h rfl
    split_ifs <;> omega
  · change ((i,j,p) = (l,k,q.map (shiftVal x 1)) ↔ (i,j,p.map (lower x)) = (l,k,q))
    induction p using WithBot.recBotCoe <;> induction q using WithBot.recBotCoe <;>
      simp [lower,shiftVal] at *
    rename_i p q
    have ne : p ≠ x := by intro e; subst p; exact h rfl
    split_ifs <;> omega

private theorem absent (x : ℕ) (b : Atom) : parent (GAtom.map (shiftVal x 1) b) ≠ ↑x := by
  change (parent b).map (shiftVal x 1) ≠ ↑x
  generalize parent b = p
  induction p using WithBot.recBotCoe with
  | bot => exact WithBot.bot_ne_coe
  | coe q =>
    intro e
    have h : shiftVal x 1 q = x := WithBot.coe_injective e
    unfold shiftVal at h
    split at h <;> omega

private theorem atom_cons (u v : Atom) (a b : List Atom) :
    u :: a ≤ v :: b ↔ u < v ∨ u = v ∧ a ≤ b := by
  rw [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq,le_iff_lt_or_eq]
  tauto

private theorem nil_atoms (a : List Atom) : [] ≤ a := not_lt.mp (List.not_lt_nil _)

private theorem atoms_nil (a : Atom) (l : List Atom) : ¬ a :: l ≤ [] :=
  not_le.mpr (List.nil_lt_cons _ _)

theorem projectWord_le (x : ℕ) (v a : List Atom) :
    projectWord x v ≤ a ↔ v ≤ a.map (GAtom.map (shiftVal x 1)) := by
  induction v generalizing a with
  | nil => exact iff_of_true (nil_atoms _) (nil_atoms _)
  | cons u v ih =>
    by_cases h : parent u = ↑x
    · have e : projectWord x (u :: v) = [GAtom.map (lower x) u] := by
        simp [projectWord,width_cons,h]
      rw [e]
      cases a with
      | nil => simp only [List.map_nil,atoms_nil]
      | cons b a =>
        have ne : u ≠ GAtom.map (shiftVal x 1) b := by
          intro z; exact absent x b (z ▸ h)
        rw [List.map_cons,atom_cons,atom_cons]
        simp only [nil_atoms,and_true,atom_hit x u b h]
        simp only [ne,false_and,or_false,le_iff_lt_or_eq]
    · have e : projectWord x (u :: v) = GAtom.map (lower x) u :: projectWord x v := by
        simp [projectWord,width_cons,h]
      rw [e]
      cases a with
      | nil => simp only [List.map_nil,atoms_nil]
      | cons b a =>
        rw [List.map_cons,atom_cons,atom_cons,ih,
          (atom_sep x u b h).1,(atom_sep x u b h).2]

private theorem word_le (A B : Forest) : gword A ≤ gword B ↔ A ≤ B := by
  rw [← not_lt,← not_lt,gword_lt_iff,Forest.lt_iff_cmp]

/-- 无需路径、标准性或闭合性，允许第一次旧号在任意深度的内价里。 -/
theorem project_le (x : ℕ) (V A : Forest) : project x V ≤ A ↔ V ≤ shift x 1 A := by
  rw [← word_le,← word_le V,project_word,gword_shift,projectWord_le]

theorem project_shift (x : ℕ) (A : Forest) : project x (shift x 1 A) = A := by
  apply le_antisymm ((project_le x _ _).mpr le_rfl)
  rw [← not_lt,← Closure.shift_lt_shift x 1,not_lt]
  exact (project_le x _ _).mp le_rfl

theorem project_mono (x : ℕ) : Monotone (project x) := by
  intro V W h
  exact (project_le _ _ _).mpr (h.trans ((project_le x W _).mp le_rfl))

/-- 两个坐标下共享闭合上界时，末路补全只需验证最小性。 -/
theorem closed_project_le (x : ℕ) (V A : Forest) (complete : Forest → Forest)
    (ext : project x V ≤ complete (project x V))
    (least : project x V ≤ A → complete (project x V) ≤ A) :
    complete (project x V) ≤ A ↔ V ≤ shift x 1 A := by
  rw [← project_le]
  exact ⟨ext.trans,least⟩

/-- 正移的两个可能正文。第二种仅发生在旧正文末笔给 x、插号后再降时。
    这里放宽了累计限制，因此复原结论也适用于真正的末裸下取。 -/
inductive Landing (x : ℕ) (A : Forest) : Forest → Prop
  | plain : Landing x A (shift x 1 A)
  | last (T : Forest) (l : List Atom) (a : Atom) (hx : parent a = ↑x)
      (ha : gword A = l ++ [a]) (ht : gword T = l.map (GAtom.map (shiftVal x 1)) ++ [a]) :
      Landing x A T

private theorem project_prefix (x : ℕ) (l v : List Atom) :
    projectWord x (l.map (GAtom.map (shiftVal x 1)) ++ v) = l ++ projectWord x v := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have e := (atom_sep x _ a (absent x a)).2.mp rfl
    rw [List.map_cons,List.cons_append,List.cons_append,← ih]
    simp only [projectWord,width_cons,if_neg (absent x a),List.take_succ_cons,List.map_cons,e]

theorem Landing.cancel {x : ℕ} {A T : Forest} (h : Landing x A T) : project x T = A := by
  cases h with
  | plain => exact project_shift _ _
  | last T l a hx ha ht =>
    apply gword_injective
    rw [project_word,ht,ha,project_prefix]
    have e : GAtom.map (lower x) a = a := by
      obtain ⟨i,j,p⟩ := a
      change p = ↑x at hx
      subst p
      change ((i,j,WithBot.map (lower x) (↑x)) : ℕ × ℕ × WithBot ℕ) = (i,j,↑x)
      simp [lower]
      rfl
    simp [projectWord,width_cons,hx,e]

theorem Landing.separate {x : ℕ} {A B T : Forest} (h : Landing x B T) (lt : A < B) :
    shift x 1 A < T := by
  rw [← not_le,← project_le,h.cancel]
  exact not_le.mpr lt

end R5Z.BT
