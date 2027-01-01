import R5ZCantorDepth
/-! All possible chains of actual support calls, including the empty chain. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {q : Queries α} {N : Names α} {x y : α} {n : ℕ}

inductive Path (q : Queries α) : α → ℕ → α → Prop where
  | here (x : α) : Path q x 0 x
  | next {x y z : α} {n : ℕ} : y ∈ q.calls x → Path q y n z → Path q x (n+1) z

theorem Path.bound (v : q.Path x n y) (s : q.Step N) (h : Fixed N x) :
    Fixed N y ∧ q.width y + n ≤ q.width x ∧ N.score y ≤ N.score x ∧
    (0 < n → N.score y < N.score x) := by
  induction v with
  | here => exact ⟨h,le_rfl,le_rfl,by omega⟩
  | next m _ ih =>
    obtain ⟨v,l,a⟩ := s.descend h m
    obtain ⟨k,u,b,_⟩ := ih v
    exact ⟨k,by omega,b.trans l.le,fun _ => b.trans_lt l⟩

theorem Step.sufficient (s : q.Step N) (write : α → List β → Option β)
    (h : Fixed N x) (b : ∀ y, ¬q.Path x n y) : q.run write n x = q.resolve write x := by
  induction n generalizing x with
  | zero => exact (b x (.here _)).elim
  | succ n ih =>
    rw [s.unfold_resolve write h]
    change ((q.calls x).mapM (q.run write n)).bind (write x) = _
    apply congrArg (fun z : Option (List β) => z.bind (write x))
    apply Table.map_same
    intro y m
    exact ih (s.descend h m).1 (fun z e => b z (.next m e))

theorem missing {write : α → List β → Option β} (v : q.Path x n y) : q.run write n x = none := by
  induction v with
  | here => rfl
  | @next x y z n k _ ih =>
    change ((q.calls x).mapM (q.run write n)).bind (write x) = none
    cases e : (q.calls x).mapM (q.run write n) with
    | none => rfl
    | some ys =>
      obtain ⟨_,t⟩ := Table.map_all.mp ⟨_,e⟩ y k
      rw [ih] at t
      contradiction

theorem Step.exact (s : q.Step N) (write : α → List β → Option β) (h : Fixed N x) (b : β) :
    q.run write n x = some b ↔ q.resolve write x = some b ∧ ∀ y, ¬q.Path x n y := by
  constructor
  · intro e
    have v : ∀ y, ¬q.Path x n y := fun y d => by rw [missing d] at e;contradiction
    exact ⟨(s.sufficient write h v).symm.trans e,v⟩
  rintro ⟨e,r⟩
  exact (s.sufficient write h r).trans e

theorem Step.induct (s : q.Step N) {P : α → Prop}
    (k : ∀ x, Fixed N x → (∀ y ∈ q.calls x, P y) → P x) (h : Fixed N x) : P x := by
  suffices ∀ n, ∀ y, Fixed N y → q.width y < n → P y from this _ x h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ b;omega
  | succ n ih =>
    intro y v b
    apply k y v
    intro t m
    obtain ⟨d,_,l⟩ := s.descend v m
    exact ih t d (by omega)

theorem Step.propagate (s : q.Step N) (write : α → List β → Option β)
    {P : α → β → Prop} (k : ∀ x, Fixed N x → ∀ ys, List.Forall₂ P (q.calls x) ys →
      ∀ b, write x ys = some b → P x b) (h : Fixed N x) :
    ∀ b, q.resolve write x = some b → P x b := by
  refine s.induct (P:=fun y => ∀ b, q.resolve write y = some b → P y b) ?_ h
  intro t u ih b e
  rw [s.unfold_resolve write u] at e
  obtain ⟨l,g,c⟩ := Option.bind_eq_some_iff.mp e
  apply k t u l _ b c
  obtain ⟨a,d⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
  exact List.forall₂_iff_get.mpr ⟨a,fun i j m => ih _ (List.getElem_mem j) _ (d i j m)⟩

end R5Z.Cantor.Queries
