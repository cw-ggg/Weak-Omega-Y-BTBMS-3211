import R5WKeysCode
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section

abbrev Plain := ℕ ×ₗ ℕ
abbrev showTape (t : Tape) := t.map toLex

def Ends (x y : Tape) := ∀ s t : List Plain,
    showTape x ++ toLex (0,0) :: s < showTape y ++ toLex (0,0) :: t

variable {J : Type} {f : J → J → Ordering} {g : J → Token} {row : J → Tape}

theorem flatten (xs ys : List J) (eq : ∀ a b, f a b = .eq ↔ a = b)
    (pos : ∀ a, toLex (0,0) < toLex (g a))
    (each : ∀ a ∈ xs, ∀ b ∈ ys, f a b = .lt → toLex (g a) < toLex (g b) ∨ g a = g b ∧ Ends (row a) (row b))
    (l : lexRun (xs.map f) ys = .lt) :
    Ends (xs.flatMap fun a => g a :: (row a ++ [(0,0)])) (ys.flatMap fun a => g a :: (row a ++ [(0,0)])) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      intro s t
      simp only [showTape,List.flatMap_nil,List.flatMap_cons,List.map_nil,List.nil_append,List.map_cons,List.cons_append]
      exact List.cons_lt_cons_iff.mpr (.inl (pos _))
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [List.map_cons,lexRun] at l
      intro s t
      simp only [showTape,List.flatMap_cons,List.cons_append,List.map_cons,List.map_append,
        List.append_assoc,List.nil_append]
      cases k : f a b with
      | gt => simp [k] at l
      | lt =>
        rcases each a (by simp) b (by simp) k with h|⟨u,h⟩
        · exact List.cons_lt_cons_iff.mpr (.inl h)
        exact List.cons_lt_cons_iff.mpr (.inr ⟨congrArg toLex u,h _ _⟩)
      | eq =>
        simp only [k] at l
        obtain rfl := (eq a b).mp k
        have h := ih ys (fun x p y q => each x (by simp [p]) y (by simp [q])) l s t
        apply List.cons_lt_cons_iff.mpr
        refine .inr ⟨rfl,?_⟩
        exact (List.lt_iff_lex_lt ..).mpr (List.Lex.append_left _ (.cons ((List.lt_iff_lex_lt ..).mp h)) _)

theorem entries_flat (a b : Column) (l : columnCmp a b = .lt)
    (ih : ∀ x ∈ a.entries, ∀ y : Expr, TBMS.Native.cmp x.2 y = .lt → Ends (traverse x.2) (traverse y)) :
    Ends (tape a) (tape b) := by
  rw [columnCmp,column_comparators] at l
  refine flatten (g := fun e => (2,e.1)) (row := fun e => traverse e.2) _ _ ?_ ?_ ?_ l
  · intro x y
    unfold entryCmp
    rw [Prod.ext_iff,← cmp_eq_iff,← Nat.compare_eq_eq]
    cases compare x.1 y.1 <;> simp
  · exact fun _ => Prod.Lex.lt_iff.mpr (.inl (by decide : 0 < (2 : ℕ)))
  intro x hx y _ c
  unfold entryCmp at c
  cases h : compare x.1 y.1 with
  | gt => simp [h] at c
  | lt => exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Nat.compare_eq_lt.mp h⟩))
  | eq => exact .inr ⟨by rw [Nat.compare_eq_eq.mp h],ih _ hx _ (by simpa [h] using c)⟩

theorem traversed (x y : Expr) (l : TBMS.Native.cmp x y = .lt) : Ends (traverse x) (traverse y) := by
  rw [traverse_eq,traverse_eq]
  rw [TBMS.Native.cmp,expr_comparators] at l
  refine flatten (g := fun _ => (1,0)) (row := tape) _ _ columnCmp_eq_iff
    (fun _ => Prod.Lex.lt_iff.mpr (.inl (by decide : 0 < (1 : ℕ)))) ?_ l
  intro a ha b _ lt
  refine .inr ⟨rfl,entries_flat _ _ lt ?_⟩
  intro u hu v w
  exact traversed _ _ w
termination_by ec x
decreasing_by exact (lt_entry _ _ hu).trans (lt_column _ _ ha)

theorem column_end (a b : Column) (l : a < b) : Ends (tape a) (tape b) :=
  entries_flat _ _ l (fun _ _ y => traversed _ y)

theorem unframe (x y : List Plain) (l : x ++ [toLex (0,0)] < y ++ [toLex (0,0)]) : x < y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact l.false.elim
    | cons b ys => exact List.Lex.nil
  | cons a xs ih =>
    cases y with
    | nil =>
      rcases List.cons_lt_cons_iff.mp l with d|⟨_,v⟩
      · rcases Prod.Lex.lt_iff.mp d with g|⟨_,g⟩ <;> exact (Nat.not_lt_zero _ g).elim
      cases xs <;> cases v
    | cons b ys => exact List.cons_lt_cons_iff.mpr ((List.cons_lt_cons_iff.mp l).imp_right fun h => ⟨h.1,ih _ h.2⟩)

theorem Ends.lt {x y : Tape} (l : Ends x y) : showTape x < showTape y := unframe _ _ (l [] [])
end
end R5WKeys
