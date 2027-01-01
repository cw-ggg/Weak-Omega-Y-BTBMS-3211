import R5ZFanHigh

/-! 整块、列展平和同一帽下的严格字典序。 -/
set_option maxHeartbeats 1600000
namespace R5ZFan
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x y : Cut} {d e : Forest} {i j : ℕ} {xs ys : List Forest}

theorem DoubleBlock.shifted (h : DoubleBlock d) (i : ℕ) : DoubleBlock (shift 1 i d) := by
  obtain ⟨p,q⟩ := h
  rw [isDouble,decide_eq_true_eq] at p
  obtain ⟨cs,g⟩ := List.head?_eq_some_iff.mp p
  obtain ⟨u⟩ := d
  rw [Tree.cols] at g;subst u
  rw [ker_shift_node,List.map_cons,double_shift]
  refine ⟨by simp [isDouble,Tree.cols],?_⟩
  rw [Tree.cols,List.tail_cons] at q ⊢
  intro c k
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp k
  have v := q b m
  cases b with
  | nil => contradiction
  | cons a cs =>
    obtain ⟨p,f⟩ := a
    change decide (1 ≤ shiftVal 1 i p) = true
    have r : 1 ≤ p := of_decide_eq_true v
    rw [shiftVal,if_pos r];exact decide_eq_true (by omega)

theorem emit_start (u : DoubleBlock d) (i : ℕ) (xs : List Forest) :
    ∃ cs, emit i (d :: xs) = doubleRoot :: cs := by
  obtain ⟨p,_⟩ := u.shifted (i-1)
  rw [isDouble,decide_eq_true_eq] at p
  obtain ⟨cs,g⟩ := List.head?_eq_some_iff.mp p
  rw [emit_cons,g,List.cons_append];exact ⟨_,rfl⟩

def Word (xs : List Forest) := ∀ d ∈ xs, DoubleBlock d

theorem Word.cons (h : Word (d :: xs)) : DoubleBlock d ∧ Word xs := List.forall_mem_cons.mp h

theorem trim_emit (h : Word (d :: xs)) (i : ℕ) :
    trim (Tree.node (emit i (d :: xs))) = shift 1 (i-1) d := by
  have v : ∀ j, segment 1 (emit j xs) = [] := by
    intro j
    cases xs with
    | nil => rfl
    | cons e ys => obtain ⟨_,g⟩ := emit_start h.cons.2.cons.1 j ys;rw [g];rfl
  obtain ⟨p,q⟩ := h.cons.1.shifted (i-1)
  rw [isDouble,decide_eq_true_eq] at p
  obtain ⟨cs,g⟩ := List.head?_eq_some_iff.mp p
  rw [g,List.tail_cons] at q
  have w : ∀ j, segment 1 (cs ++ emit j xs) = cs := by
    intro j
    rw [segment,List.takeWhile_append_of_pos q,← segment,v,List.append_nil]
  rw [emit_cons,g,List.cons_append,trim,Tree.cols,List.tail_cons,w]
  have z (E : Forest) : Tree.node E.cols = E := by cases E;rfl
  conv => rhs; rw [← z (shift 1 (i-1) d),g]
  rfl

theorem prepend_columns {cs ds : List Column} (bs : List Column) (u : board cs < board ds) :
    board (bs ++ cs) < board (bs ++ ds) := by
  induction bs with
  | nil => exact u
  | cons a bs ih => exact List.Lex.cons ih

theorem emit_lt (h : Word xs) (g : Word ys) (l : xs < ys) (i : ℕ) :
    board (emit i xs) < board (emit i ys) := by
  induction ys generalizing i xs with
  | nil => exact (List.not_lt_nil _ l).elim
  | cons e ys ih =>
    cases xs with
    | nil =>
      obtain ⟨_,k⟩ := emit_start g.cons.1 i ys
      rw [k];exact List.Lex.nil
    | cons d xs =>
      rcases List.cons_lt_cons_iff.mp l with f|⟨rfl,v⟩
      · rw [← board_lt]
        by_contra! r
        have y := trim_mono r
        rw [trim_emit h,trim_emit g] at y
        exact y.not_gt ((shift_lt_shift _ _).mpr f)
      rw [emit_cons,emit_cons];exact prepend_columns _ (ih h.cons.2 g.cons.2 v _)

theorem prepend_strict (f : Forest) : StrictMono (prepend f) := by
  intro xs ys l
  cases ys with
  | nil => exact (List.not_lt_nil _ l).elim
  | cons y ys =>
    cases xs with
    | nil =>
      rw [prepend,prepend];split
      · exact List.Lex.cons List.Lex.nil
      next t => exact List.Lex.rel (lt_of_not_ge t)
    | cons x xs =>
      have k : x ≤ y := (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun r => r.1.le)
      rw [prepend,prepend]
      by_cases h : y ≤ f
      · rw [if_pos h,if_pos (k.trans h)];exact List.Lex.cons l
      rw [if_neg h];split
      · exact List.Lex.rel (lt_of_not_ge h)
      exact l

theorem same_high (s : Strong x.val.val) (t : Strong y.val.val) (w : high x.val.val = high y.val.val)
    (l : x.val.val < y.val.val) : letters x.val.val < letters y.val.val := by
  have hx := rebuild s
  have hy := rebuild t
  rw [w] at hx
  have z : doubles x.val.val < doubles y.val.val := by
    by_contra! u
    rcases u.eq_or_lt with f|f
    · rw [← f,hy] at hx;exact l.ne' hx
    have k := emit_lt (xs:=doubles y.val.val) (ys:=doubles x.val.val)
      (fun _ m => doubles_block ((strong_raw _).mp t).1 m)
      (fun _ m => doubles_block ((strong_raw _).mp s).1 m) f (high y.val.val).cols.length
    have g := (board_lt _ _).mpr (prepend_columns (high y.val.val).cols k)
    rw [hx,hy] at g;exact l.not_gt g
  rw [letters,letters,← cut_len,← cut_len,w];split
  · exact prepend_strict _ z
  exact z

theorem letters_strict (s : Strong x.val.val) (t : Strong y.val.val) (l : x.val.val < y.val.val) :
    letters x.val.val < letters y.val.val := by
  rcases (high_mono s t l.le).eq_or_lt with e|k
  · exact same_high s t e l
  exact high_change s t k

theorem letters_rank (s : Strong x.val.val) (t : Strong y.val.val) :
    letters x.val.val < letters y.val.val ↔ R5TriProbe.R x < R5TriProbe.R y := by
  rw [R5TriProbe.compare]
  refine ⟨fun l => ?_,letters_strict s t⟩
  by_contra! h
  rcases h.eq_or_lt with e|k
  · rw [e] at l;exact lt_irrefl _ l
  exact l.not_gt (letters_strict t s k)

theorem letters_inj (s : Strong x.val.val) (t : Strong y.val.val)
    (e : letters x.val.val = letters y.val.val) : x = y := by
  apply R5Series.Figure.Gate.Anchor.eq_rank
  exact le_antisymm (le_of_not_gt (fun k => e.not_gt ((letters_rank t s).mpr k)))
    (le_of_not_gt (fun k => e.not_lt ((letters_rank s t).mpr k)))
end R5ZFan
