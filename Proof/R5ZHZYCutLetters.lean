import R5ZHZYCutDefs
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
theorem ew : e < w := WithBot.bot_lt_coe _
theorem wd (i : ℕ) : w < d i := WithBot.coe_lt_coe.mpr (LetterHeight.bot_lt ..)
theorem dS (i : ℕ) : d i < S := WithBot.coe_lt_coe.mpr
  (LetterHeight.atom_lt.mpr (.inr ⟨rfl,WithTop.coe_lt_top _⟩))
@[simp] theorem dd {i j : ℕ} : d i < d j ↔ i < j := by simp [d,LetterHeight.atom_lt]
theorem validE (x : ℕ) : Valid x e := ⟨bot_le,trivial⟩
theorem validW (x : ℕ) : Valid x w := ⟨((wd 0).trans (dS 0)).le,trivial⟩
theorem validD {i : ℕ} (h : i < x) : Valid x (d i) :=
  ⟨(dS _).le,Or.inr (WithTop.coe_lt_coe.mpr h)⟩
theorem validS (x : ℕ) : Valid x S := ⟨le_rfl,Or.inl rfl⟩

theorem strict_move (c t : ℕ) : StrictMono (move c t) := (LetterHeight.strict_move c t).withBot_map
@[simp] theorem move_e (c t : ℕ) : move c t e = e := rfl
@[simp] theorem move_S (c t : ℕ) : move c t S = S := rfl
@[simp] theorem move_d (c t i : ℕ) : move c t (d i) = d (bump c t i) := rfl
@[simp] theorem move_zero (c : ℕ) : move c 0 = id := by
  funext a
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe l =>
    change (↑(LetterHeight.move c 0 l) : Letter) = ↑l
    cases l using WithBot.recBotCoe with
    | bot => rfl
    | coe z => simp [LetterHeight.move,show bump c 0 = id by funext v; simp [bump]]

theorem valid_move (h : Valid u a) (c t : ℕ) : Valid (bump c t u) (move c t a) := by
  refine ⟨(strict_move c t).monotone h.1,?_⟩
  cases a using WithBot.recBotCoe with
  | bot => trivial
  | coe l => exact LetterHeight.legal_move (u:=u) (a:=l) h.2 _ _

theorem move_fixed (h : Valid u a) (t : ℕ) : move u t a = a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe l => exact congrArg (fun z : LetterHeight.Letter => (z : Letter)) (LetterHeight.move_fixed (a:=l) (u:=u) h.2 t)
theorem valid_mono (h : Valid u a) (hu : u ≤ x) : Valid x a := by
  have l := valid_move h u (x-u)
  rwa [move_fixed h,bump,if_neg (lt_irrefl _),Nat.add_sub_of_le hu] at l

theorem align (h : Valid u a) (t : ℕ) : raise (u+1) t (height u a) = height (u+t) a := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe l => exact LetterHeight.align (u:=u) (a:=l) h.2 _

theorem raise_height (c t u : ℕ) (a : Letter) :
    raise (c+1) t (height u a) = height (bump c t u) (move c t a) := by
  cases a using WithBot.recBotCoe with
  | bot => rfl
  | coe l => exact LetterHeight.raise_height c t u l

theorem cmp_height {b : Letter} (ha : Valid u a) (hb : Valid u b) :
    TBMS.Native.cmp (height u a) (height u b) = compare a b := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe
  · rfl
  · rename_i l
    rw [compare_lt_iff_lt.mpr (WithBot.bot_lt_coe _)]
    change TBMS.Native.cmp .nil (LetterHeight.height u l) = _
    cases h : LetterHeight.height u l with
    | nil => exact (LetterHeight.height_ne _ _ h).elim
    | snoc g _ => simp [TBMS.Native.cmp,expr_comparators,Expr.columns]; cases g.columns <;> rfl
  · rename_i l
    rw [compare_gt_iff_gt.mpr (WithBot.bot_lt_coe _)]
    change TBMS.Native.cmp (LetterHeight.height u l) .nil = _
    cases h : LetterHeight.height u l with
    | nil => exact (LetterHeight.height_ne _ _ h).elim
    | snoc g _ => simp [TBMS.Native.cmp,expr_comparators,Expr.columns]; cases g.columns <;> rfl
  · rename_i l k
    change TBMS.Native.cmp (LetterHeight.height u l) (LetterHeight.height u k) = _
    have hl : LetterHeight.Legal u l := ha.2
    have hk : LetterHeight.Legal u k := hb.2
    rw [LetterHeight.cmp_height hl hk]
    rcases lt_trichotomy l k with h | rfl | h
    · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (WithBot.coe_lt_coe.mpr h)]
    · simp
    · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (WithBot.coe_lt_coe.mpr h)]

theorem cmp_retain {b : Letter} (ha : Valid u a) (hb : Valid (u+t) b) :
    TBMS.Native.cmp (raise (u+1) t (height u a)) (height (u+t) b) = compare a b := by
  rw [align ha,cmp_height (valid_mono ha (Nat.le_add_right u t)) hb]

/- 依 LetterCopy 的原生归纳扩充到裸头。 -/
def shift (c d : Nat) (h : (ℕ × Letter)) : (ℕ × Letter) := (bump c d h.1, move c d h.2)

theorem raised_entry (c d u : Nat) (h : (ℕ × Letter)) :
    raised (c+1) d (entry u h) = entry (bump c d u) (shift c d h) := by
  simp only [raised, entry, bump_printed, raise_height, shift]

theorem raise_physical (c d u : Nat) (s : Row) :
    raiseColumn (c+1) d (physical u s) = physical (bump c d u) (s.map (shift c d)) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s h ih =>
    have aux (x : Nat) (q : Row) (p : (ℕ × Letter)) :
        physical x (q ++ [p]) = (physical x q).snoc (p.1+1) (height x p.2) := by
      rw [physical, List.map_append, Column.ofEntries, List.foldl_append]; rfl
    rw [aux, raiseColumn, ih, List.map_append, List.map_singleton, aux, bump_printed,
      raise_height]; rfl

@[simp] theorem entries_physical (u : Nat) (s : Row) :
    (physical u s).entries = s.map (entry u) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s h ih =>
    unfold physical Column.ofEntries at *
    rw [List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil,
      Column.entries, ih]

/-- The Raw scan returns the actual donor entries beginning at the abstract cursor. -/
theorem retain_cursor {u d : Nat} {s q : Row} (hs : Good u s) (hq : Good (u+d) q) :
    retain (u+1) d (s.map (entry u)) (q.map (entry (u+d))) =
      (s.drop (cursor (letters s) (letters q))).map (entry u) := by
  induction s generalizing q with
  | nil => rw [List.map_nil, retain]; simp
  | cons x xs ih =>
    induction q with
    | nil => rw [List.map_nil, List.map_cons, retain, letters, letters, List.map_cons,
        List.map_nil, cursor, List.drop_zero, List.map_cons]
    | cons y ys jh =>
      have hx := hs x List.mem_cons_self
      have hy := hq y List.mem_cons_self
      have hxs : Good u xs := fun z hz => hs z (List.mem_cons_of_mem _ hz)
      have hys : Good (u+d) ys := fun z hz => hq z (List.mem_cons_of_mem _ hz)
      rw [List.map_cons, List.map_cons, retain]
      change (match TBMS.Native.cmp (raise (u+1) d (height u x.2)) (height (u+d) y.2) with
        | .lt => _ | .eq => _ | .gt => _) = _
      rw [cmp_retain hx.2 hy.2, letters, letters, List.map_cons, List.map_cons, cursor]
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · rw [compare_lt_iff_lt.mpr h, if_pos h, List.drop_succ_cons]
        exact ih hxs hq
      · rw [compare_eq_iff_eq.mpr h, if_neg (not_lt.mpr h.ge), if_pos h, List.drop_succ_cons]
        exact ih hxs hys
      · rw [compare_gt_iff_gt.mpr h, if_neg (not_lt.mpr h.le), if_neg h.ne']
        exact jh hys

theorem snoc (u : ℕ) (s : Row) (p : ℕ) (a : Letter) :
    physical u (s ++ [(p,a)]) = (physical u s).snoc (p+1) (height u a) := by
  rw [physical,List.map_append,Column.ofEntries,List.foldl_append]; rfl

theorem unique (hs : Good u s) (hq : Good u q) (h : physical u s = physical u q) : s = q := by
  have eq := congrArg Column.entries h
  rw [entries_physical, entries_physical] at eq
  clear h
  induction s generalizing q with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases q with
    | nil => simp at eq
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      have ee := eq.1
      simp only [entry,Prod.mk.injEq,Nat.add_right_cancel_iff] at ee
      have a := (cmp_eq_iff _ _).mpr ee.2
      rw [cmp_height (hs _ List.mem_cons_self).2 (hq _ List.mem_cons_self).2,compare_eq_iff_eq] at a
      exact congrArg₂ List.cons (Prod.ext ee.1 a) (ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun z hz => hq z (List.mem_cons_of_mem _ hz)) eq.2)
end R5ZHZYCut
