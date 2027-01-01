import R5ZCantorNormal
/-! The vector view and concatenation followed by the stack reduction of Expr::normal. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type} {r : α → Ordinal.{0}} {lt : α → α → Bool}


def unrollStep (prev : Form α → List (Form α)) : Form α → List (Form α)
  | zero => []
  | atom x => [atom x]
  | more e t => e :: prev t

def unroll : ℕ → Form α → List (Form α) :=
  Nat.rec (motive:=fun _ => Form α → List (Form α)) (fun _ => []) (fun _ => unrollStep)

theorem unroll_eq {a : Form α} {n : ℕ} (h : depth a ≤ n) : unroll n a = parts a := by
  induction n generalizing a with
  | zero => exact ((depth_pos a).not_ge h).elim
  | succ n ih =>
    cases a with
    | zero | atom => rfl
    | more e t =>
      change max (depth e) (depth t) + 1 ≤ n+1 at h
      exact congrArg (List.cons e) (ih (show depth t ≤ n by omega))

theorem subdepth {a b : Form α} (m : b ∈ parts a) : depth b ≤ depth a := by
  induction a with
  | zero => exact (List.not_mem_nil m).elim
  | atom => obtain rfl := List.mem_singleton.mp m; exact le_rfl
  | more e t _ it =>
    change depth b ≤ max (depth e) (depth t) + 1
    rcases List.mem_cons.mp m with rfl|p
    · omega
    have := it p
    omega

def pieces (a : Sized α) : List (Sized α) :=
  (unroll a.budget a.term).attach.map fun u =>
    ⟨u.val,a.budget,(subdepth (show u.val ∈ parts a.term from unroll_eq a.bound ▸ u.property)).trans a.bound⟩

theorem term_parts (a : Sized α) : (pieces a).map Sized.term = parts a.term := by
  rw [pieces,List.map_map]
  change (unroll a.budget a.term).attach.map Subtype.val = _
  simp [unroll_eq a.bound]

theorem Normal.parts_val {e : Form α} (h : Normal r e) :
    ((parts e).map (fun t => ω ^ val r t)).sum = val r e := by
  induction h with
  | empty => rfl
  | leaf w => exact (add_zero _).trans w
  | @add e t _ _ _ _ _ it =>
    change ω ^ val r e + ((parts t).map (fun u => ω ^ val r u)).sum = _
    rw [it,val_more]

theorem all_pieces {s : Sized α} (h : Normal r s.term) :
    (∀ x ∈ pieces s, Normal r x.term) ∧ sum r (pieces s) = val r s.term := by
  constructor
  · intro x m
    exact (h.member (term_parts s ▸ List.mem_map_of_mem (f:=Sized.term) m)).1
  have e := h.parts_val
  rw [← term_parts s,List.map_map] at e
  exact e

def plus (lt : α → α → Bool) (a b : Sized α) := normalize lt (pieces a ++ pieces b)

theorem plus_spec (l : Accurate r lt) {a b : Sized α}
    (p : Normal r a.term) (q : Normal r b.term) :
    Normal r (plus lt a b).term ∧ val r (plus lt a b).term = val r a.term + val r b.term := by
  obtain ⟨ma,va⟩ := all_pieces p
  obtain ⟨mb,vb⟩ := all_pieces q
  obtain ⟨u,k⟩ := normalize_spec l (pieces a ++ pieces b) (List.forall_mem_append.mpr ⟨ma,mb⟩)
  rw [sum,List.map_append,List.sum_append] at k
  exact ⟨u,k.trans (congrArg₂ (· + ·) va vb)⟩

open BTBMS (Forest)
open R5WReselectReview (Cut)
open R5TriProbe (R)

def BT.add (a b : Forest) : Forest := BT.expand (plus Blt (BT.cnf a) (BT.cnf b))

theorem BT.add_rank (x y : Cut) : ∃ z : Cut, BT.add x.val.val y.val.val = z.val.val ∧ R z = R x + R y := by
  obtain ⟨h,k⟩ := plus_spec blt (read x).1 (read y).1
  obtain ⟨z,w,v⟩ := output _ h
  rw [k,(read x).2,(read y).2] at v
  exact ⟨z,w,v⟩

end R5Z.Cantor
