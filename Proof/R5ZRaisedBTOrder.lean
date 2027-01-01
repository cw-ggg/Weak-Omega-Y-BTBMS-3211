import R5ZRaisedBTWrite

/-! 比较整片，允许短片为长片的真前缀。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}



structure Cmp {α : Type} [LinearOrder α] (x y a b : α) : Prop where
  lt : x < y ↔ a < b
  gt : y < x ↔ b < a

namespace Cmp
variable {α : Type} [LinearOrder α] {x y a b : α} {xs ys as bs : List α}

theorem eq (h : Cmp x y a b) : x = y ↔ a = b := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,h.lt,h.gt]

theorem flip (h : Cmp x y a b) : Cmp y x b a := ⟨h.gt,h.lt⟩

theorem less (h : x < y) (k : a < b) : Cmp x y a b :=
  ⟨iff_of_true h k,iff_of_false h.not_gt k.not_gt⟩

theorem cons (h : Cmp x y a b) (k : Cmp xs ys as bs) : Cmp (x::xs) (y::ys) (a::as) (b::bs) := by
  constructor
  · rw [List.cons_lt_cons_iff,List.cons_lt_cons_iff,h.lt,h.eq,k.lt]
  rw [List.cons_lt_cons_iff,List.cons_lt_cons_iff,h.gt,h.flip.eq,k.gt]

theorem diff (h : Cmp x y a b) (k : x ≠ y) : Cmp (x::xs) (y::ys) (a::as) (b::bs) := by
  rcases lt_or_gt_of_ne k with t|t
  · exact less (List.Lex.rel t) (List.Lex.rel (h.lt.mp t))
  exact (less (List.Lex.rel t) (List.Lex.rel (h.gt.mp t))).flip
end Cmp

variable {p q r : ℕ} {as bs es ts : List Column}

theorem live_cmp (a : Link s t f) (l : Live s p) (j : Live s q) : Cmp p q (f p) (f q) := by
  rcases lt_trichotomy p q with h|rfl|h
  · exact .less h (a.lt _ _ l j h)
  · exact ⟨by simp,by simp⟩
  exact (.less h (a.lt _ _ j l h) : Cmp q p (f q) (f p)).flip

theorem board_cmp : Cmp (.node cs : Forest) (.node ds) (.node as) (.node bs) ↔
    Cmp (board cs) (board ds) (board as) (board bs) := by
  constructor <;> rintro ⟨l,k⟩ <;> constructor <;> simp only [board_lt] at * <;> assumption

theorem gap_strict (l : p < r) (e : Exit p cs) (w : Exit p ds)
    (k : (.node ([]::as) : Forest) < .node ([]::bs)) :
    board (bare p :: (paintAll r p as ++ cs)) < board (bare p :: (paintAll r p bs ++ ds)) := by
  have st := (split_paint l as e).1
  have en := (split_paint l bs w).1
  apply List.Lex.cons
  change board (paintAll r p as ++ cs) < board (paintAll r p bs ++ ds)
  apply lt_of_not_ge
  intro v
  have t := segment_mono p v
  rw [st,en] at t
  exact t.not_gt (painted l (((List.cons_lt_cons_iff.mp ((board_lt _ _).mp k)).resolve_left
    (lt_irrefl _)).2))

theorem cancel (u a b : List Column) : board (u ++ a) < board (u ++ b) ↔ board a < board b := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change tokens x :: board (u ++ a) < tokens x :: board (u ++ b) ↔ _
    simp only [List.cons_lt_cons_iff,lt_self_iff_false,true_and,false_or,ih]

theorem equal_gap (a : Cmp (board cs) (board ds) (board es) (board ts)) (u v : List Column) :
    Cmp (board (u ++ cs)) (board (u ++ ds)) (board (v ++ es)) (board (v ++ ts)) := by
  constructor <;> rw [cancel,cancel]
  · exact a.lt
  exact a.gt
variable {p q : ℕ} {x y a b : Forest} {es us : Slots}

theorem slot (w : Link s t f) (l : Live s p) (r : Live s q) (k : Cmp x y a b) :
    Cmp (toLex (p,x)) (toLex (q,y)) (toLex (f p,a)) (toLex (f q,b)) := by
  have h := live_cmp w l r
  constructor
  · simp only [Prod.Lex.lt_iff,ofLex_toLex,h.lt,h.eq,k.lt]
  simp only [Prod.Lex.lt_iff,ofLex_toLex,h.gt,h.flip.eq,k.gt]

theorem rows (w : Link s t f) (l : ∀ e ∈ es, Live s e.1) (r : ∀ e ∈ us, Live s e.1)
    (k : ∀ e ∈ es, ∀ a ∈ us, Cmp e.2.1 a.2.1 e.2.2 a.2.2) :
    Cmp (tokens (src es)) (tokens (src us)) (tokens (dst f es)) (tokens (dst f us)) := by
  induction es generalizing us with
  | nil => cases us with
    | nil => exact ⟨Iff.rfl,Iff.rfl⟩
    | cons => exact .less List.Lex.nil List.Lex.nil
  | cons e es ih =>
    cases us with
    | nil => apply Cmp.flip;exact .less List.Lex.nil List.Lex.nil
    | cons a us =>
      exact (slot w (l _ (.head _)) (r _ (.head _)) (k _ (.head _) _ (.head _))).cons
        (ih (fun _ m => l _ (.tail _ m)) (fun _ m => r _ (.tail _ m))
          (fun _ m _ j => k _ (.tail _ m) _ (.tail _ j)))

theorem bare_lt (v : port ((p,x)::c) = none) : tokens (bare p) < tokens ((p,x)::c) := by
  obtain ⟨cs⟩ := x
  cases cs with
  | nil => cases c with
    | nil => contradiction
    | cons => exact List.Lex.cons List.Lex.nil
  | cons => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(board_lt _ _).mpr List.Lex.nil⟩))


end R5ZRaisedBT
