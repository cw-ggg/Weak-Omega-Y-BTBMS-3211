import R5ZFeeRanksMove
/-! 真正要重号的外名，包括发出者原价的各棵头。每个未满主点只检查自己价格表的来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 2150000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {x q d i j r f m : ℕ} {A : Table}
    {H h g l : Addr} {M : Sheet α} {D P : List (Slot α)} {a : Letter α} {use : α → ℕ → Prop}

structure LocalNames (A : Table) (M : Sheet α) (use : α → ℕ → Prop) : Prop where
  empty : ∀ i, ¬ use ⊥ i
  single : ∀ ⦃m i⦄, use (M.name m) i → i = m
  privateTip : ∀ ⦃f m h⦄, Pieces.Issuer A f m h → publicAt A m → ¬ M.plus f →
    ∀ ⦃i⦄, use (M.packet f) i → (i = m ∨ i ∈ pathOf A m) ∧ M.name i ≤ M.packet f

def LetterNames (A : Table) (M : Sheet α) (use : α → ℕ → Prop) (x : ℕ) (a : Letter α) :=
  ∀ ⦃i⦄, use (ofLex a).2 i → i ∈ pathOf A x ∧ M.name i ≤ (ofLex a).2

def AllNames (A : Table) (M : Sheet α) (use : α → ℕ → Prop) (x : ℕ) (D : List (Slot α)) :=
  ∀ t ∈ D, LetterNames A M use x (ofLex t).2

theorem AllNames.add (p : AllNames A M use x P) (d : AllNames A M use x D) :
    AllNames A M use x (credit P D) := fun t y => (credit_mem y).elim (p t) (d t)

theorem AllNames.reduced (p : AllNames A M use x D) : AllNames A M use x (reduce D) :=
  fun t y => p t (reduced_mem y)

theorem AllNames.change (p : AllNames A M use x D) (t : ∀ ⦃i⦄, i ∈ pathOf A x → i ∈ pathOf A j) :
    AllNames A M use j D := fun _ y ⦃_⦄ b => ⟨t (p _ y b).1,(p _ y b).2⟩

theorem LetterNames.one (k : LetterNames A M use x a) (m : ℕ) : AllNames A M use x [mark m a] := by
  intro _ y;obtain rfl := List.mem_singleton.mp y;exact k

theorem public_in_path (v : i ∈ pathOf A x) : publicAt A i :=
  (path_mem.mp v).2.elim Or.inl (fun t => .inr t.1)

theorem path_close (v : i ∈ pathOf A x) (k : j = i ∨ j ∈ pathOf A i) : j ∈ pathOf A x := by
  rcases k with rfl|t
  · exact v
  rw [← path_before v] at t;exact (List.mem_filter.mp t).1

namespace LocalNames
variable (a0 : LocalNames A M use)
include a0

theorem pure (x d : ℕ) : LetterNames A M use x (pureFee d) := fun ⦃i⦄ t => (a0.empty i t).elim

theorem issued (v : l.q ∈ pathOf A x) (t : Direct A l.q f) : LetterNames A M use x (M.issue A f l) := by
  rw [Sheet.issue]
  cases e : main A f l with
  | none => exact a0.pure _ _
  | some g =>
    dsimp only
    split
    · intro i b;obtain rfl := a0.single b;exact ⟨v,le_rfl⟩
    next u =>
      obtain ⟨k,p,_⟩ := (main_some.mp e).1
      have y : Pieces.Issuer A f l.q g := ⟨t,⟨k,fun ⦃_ _⦄ b => le_of_not_gt fun z => u (.inl ⟨_,_,z,b⟩)⟩,p⟩
      intro i b
      obtain ⟨h,w⟩ := a0.privateTip y (public_in_path v) (fun e => u (.inr e)) b
      exact ⟨path_close v h,w⟩

theorem nominal (v : h.q ∈ pathOf A x) : LetterNames A M use x (M.nominal A x i h) := by
  rw [Sheet.nominal]
  split
  · rw [Sheet.old]
    cases e : cover A h.q x with
    | none => exact a0.pure _ _
    | some f => exact a0.issued v (cover_some.mp e).1
  exact a0.pure _ _

theorem settled (v : h.q ∈ pathOf A x) : LetterNames A M use x (M.settleLow A x h) := by
  rw [Sheet.settleLow]
  cases e : cover A h.q x with
  | none => exact a0.pure _ _
  | some f =>
    dsimp only
    split
    · exact a0.issued v (cover_some.mp e).1
    split
    next u => exact a0.issued v u
    exact a0.pure _ _

theorem cut (p : AllNames A M use j D) (v : A h x j) (b : secondRow ≤ h) :
    AllNames A M use x (cutTail (M.name x) D) := by
  induction D with
  | nil => intro _ y;contradiction
  | cons t D ih =>
    rw [cutTail]
    by_cases y : hit (M.name x) (ofLex t).2
    · rw [if_pos y,Projection.bill,up,if_pos y]
      exact (a0.pure _ _).one _
    rw [if_neg y,Projection.bill,up,if_neg y]
    intro w e
    rcases List.mem_cons.mp e with rfl|e
    · intro i k
      obtain ⟨z,u⟩ := p _ List.mem_cons_self k
      exact ⟨restore_path v b (M.mono.lt_iff_lt.mp (u.trans_lt (lt_of_not_ge y))) z,u⟩
    exact ih (fun t h => p _ (List.mem_cons_of_mem _ h)) _ e
end LocalNames
end
end R5Z.Fee
