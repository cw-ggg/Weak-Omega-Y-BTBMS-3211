import R5ZFanCap

/-! 末裸例外下的严格保序。先把较小一侧全部升号，仍严格小于较大一侧的帽。 -/
set_option maxHeartbeats 1600000
namespace R5ZFan
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {α β : Type}

private theorem finish_map (f g : α → α) (k : α → β) (F G : β → β)
    (u : ∀ a, k (f a) = F (k a)) (v : ∀ a, k (g a) = G (k a)) (xs : List α) :
    (finish f g xs).map k = finish F G (xs.map k) := by
  rcases List.eq_nil_or_concat xs with rfl|⟨l,x,rfl⟩
  · rfl
  rw [List.concat_eq_append,finish_snoc,List.map_append,List.map_cons,List.map_nil,List.map_append,
    List.map_cons,List.map_nil,finish_snoc,List.map_map,List.map_map,v,show k ∘ f = F ∘ k from funext u]

section
variable [LinearOrder α] [LinearOrder β] {f g : α → β} {xs ys : List α}

omit [LinearOrder α] in
private theorem finish_le (h : ∀ x ∈ xs, g x ≤ f x) : finish f g xs ≤ xs.map f := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.map_cons]
    by_cases n : xs = []
    · subst xs
      change [g x] ≤ [f x]
      rcases (h x (.head _)).eq_or_lt with e|l
      · rw [e]
      exact le_of_lt (List.Lex.rel l)
    rw [finish_cons _ _ _ _ n];exact List.cons_le_cons _ (ih (fun a m => h a (.tail _ m)))

private theorem finish_lt (m : StrictMono f) (h : ∀ y ∈ ys, ∀ x, x < y → f x < g y)
    (l : xs < ys) : xs.map f < finish f g ys := by
  induction ys generalizing xs with
  | nil => exact (List.not_lt_nil _ l).elim
  | cons y ys ih =>
    by_cases n : ys = []
    · subst ys
      change _ < [g y]
      cases xs with
      | nil => exact List.Lex.nil
      | cons x xs =>
        have t := (List.cons_lt_cons_iff.mp l).resolve_right (fun q => List.not_lt_nil _ q.2)
        exact List.Lex.rel (h y (.head _) x t)
    rw [finish_cons _ _ _ _ n]
    cases xs with
    | nil => exact List.Lex.nil
    | cons x xs =>
      rcases List.cons_lt_cons_iff.mp l with r|⟨rfl,r⟩
      · exact List.Lex.rel (m r)
      exact List.Lex.cons (ih (fun a u => h a (.tail _ u)) r)
end

abbrev Q := Token Forest

def shiftEntry (p : Q) : Q := toLex ((ofLex p).1+1,Tree.map Nat.succ (ofLex p).2)

def endEntry (c : Column) (p : Q) : Q := toLex (tip capBT c (ofLex p))

def shiftSlot (v : List Q) := v.map shiftEntry

def endSlot (v : List Q) := tokens (capCol capBT (v.map ofLex))

private theorem map_lt {x y : Forest} (l : x < y) : Tree.map Nat.succ x < Tree.map Nat.succ y := by
  have h := (shift_lt_shift 0 1).mpr l
  have k : shiftVal 0 1 = Nat.succ := by funext p;simp [shiftVal]
  rwa [shift,shift,k] at h

private theorem entry_mono : StrictMono shiftEntry := by
  intro a b h
  rw [shiftEntry,shiftEntry,Prod.Lex.lt_iff]
  rcases Prod.Lex.lt_iff.mp h with k|⟨e,k⟩
  · exact .inl (Nat.succ_lt_succ k)
  exact .inr ⟨congrArg Nat.succ e,map_lt k⟩

private theorem slot_mono : StrictMono shiftSlot := by
  intro a b l
  induction b generalizing a with
  | nil => exact (List.not_lt_nil _ l).elim
  | cons p ps ih =>
    cases a with
    | nil => exact List.Lex.nil
    | cons q qs =>
      rcases List.cons_lt_cons_iff.mp l with r|⟨rfl,r⟩
      · exact List.Lex.rel (entry_mono r)
      exact List.Lex.cons (ih r)

private theorem shift_slot (c : Column) : tokens (Tree.mapCol Nat.succ c) = shiftSlot (tokens c) := by
  rw [shiftSlot,treeMapCol_eq_map,tokens,tokens,List.map_map,List.map_map];rfl

private theorem end_slot (c : Column) : tokens (capCol capBT c) = endSlot (tokens c) := by
  simp [endSlot,tokens,List.map_map,show (ofLex ∘ toLex : ℕ × Forest → ℕ × Forest) = id from rfl]

private theorem end_column (c : Column) : endSlot (tokens c) =
    finish shiftEntry (endEntry c.dropLast) (tokens c) := by
  rw [← end_slot,capCol,tokens,tokens]
  apply finish_map <;> intro <;> rfl

private theorem board_cap (f : Forest) : board (capBT f).cols = finish shiftSlot endSlot (board f.cols) := by
  rw [cap_eq,step,Tree.cols,board,board]
  exact finish_map _ _ _ _ _ shift_slot end_slot _

private theorem board_shift (f : Forest) : board (Tree.map Nat.succ f).cols = (board f.cols).map shiftSlot := by
  cases f;rw [Tree.map,Tree.cols,Tree.cols,treeMapCols_eq_map,board,board,List.map_map,List.map_map]
  exact List.map_congr_left (fun _ _ => shift_slot _)

private theorem board_iff (f g : Forest) : f < g ↔ board f.cols < board g.cols := by
  cases f;cases g;exact board_lt _ _

private theorem tip_no (c : Column) (e : ℕ × Forest) (n : ¬ (Keep c ∧ e = (0,.empty))) :
    tip capBT c e = (e.1+1,capBT e.2) := by rw [tip,if_neg n]

private theorem tip_yes (c : Column) (e : ℕ × Forest) (n : Keep c ∧ e = (0,.empty)) :
    tip capBT c e = (0,capBT e.2) := by rw [tip,if_pos n]

theorem cap_le (f : Forest) : capBT f ≤ Tree.map Nat.succ f := by
  induction f using (measure mu).wf.induction with
  | h f ih =>
    rw [← not_lt,board_iff,not_lt,board_cap,board_shift]
    apply finish_le
    intro p m
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    rw [end_column,shiftSlot]
    apply finish_le
    intro q m
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,j⟩ := List.mem_iff_getElem?.mp k
    have b := ih e.2 (mu_lt_of_colAt_E2 [] f i (col:=c)
      (by rw [Tree.colAt,Tree.forestAt,Option.bind_some];exact j) t)
    rw [endEntry,shiftEntry,Prod.Lex.le_iff]
    by_cases n : Keep c.dropLast ∧ e = (0,.empty)
    · simp only [ofLex_toLex];erw [tip_yes _ _ n];exact .inl (Nat.succ_pos _)
    simp only [ofLex_toLex];erw [tip_no _ _ n];exact .inr ⟨rfl,b⟩

theorem earlier {f g : Forest} (l : f < g) : Tree.map Nat.succ f < capBT g := by
  induction g using (measure mu).wf.induction generalizing f with
  | h g ih =>
    rw [board_iff,board_cap,board_shift]
    refine finish_lt slot_mono ?_ ((board_iff _ _).mp l)
    intro p m q v
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    rw [end_column,shiftSlot]
    refine finish_lt entry_mono ?_ v
    intro t r a u
    obtain ⟨e,y,rfl⟩ := List.mem_map.mp r
    obtain ⟨i,j⟩ := List.mem_iff_getElem?.mp k
    have b := mu_lt_of_colAt_E2 [] g i (col:=c)
      (by rw [Tree.colAt,Tree.forestAt,Option.bind_some];exact j) y
    have n : ¬ (Keep c.dropLast ∧ e = (0,Tree.empty)) := by
      intro w
      rw [w.2] at u
      exact (min_pair (ofLex a)).not_gt u
    rw [endEntry,shiftEntry,Prod.Lex.lt_iff]
    simp only [ofLex_toLex];erw [tip_no _ _ n]
    rcases Prod.Lex.lt_iff.mp u with t|⟨t,d⟩
    · exact .inl (Nat.succ_lt_succ t)
    exact .inr ⟨congrArg Nat.succ t,ih _ b d⟩

theorem cap_strict : StrictMono capBT := fun _ _ h => (cap_le _).trans_lt (earlier h)

theorem lift_strict {x y : Forest} (u : x.cols.head? = some []) (v : y.cols.head? = some [])
    (l : x < y) : lift x < lift y := by
  have a : Tree.node x.cols.tail < (Tree.node y.cols.tail : Forest) := by
    obtain ⟨_,e⟩ := List.head?_eq_some_iff.mp u
    obtain ⟨_,g⟩ := List.head?_eq_some_iff.mp v
    rw [board_iff,e,g,board,board,List.map_cons,List.map_cons,List.cons_lt_cons_iff] at l
    rw [board_lt,e,g];exact (l.resolve_left (lt_irrefl _)).2
  rw [lift,lift,board_lt]
  exact List.Lex.cons ((board_iff _ _).mp (cap_strict a))
end R5ZFan
