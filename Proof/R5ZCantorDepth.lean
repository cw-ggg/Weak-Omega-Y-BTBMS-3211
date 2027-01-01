import R5ZCantorCalls
import R5ZCantorSequence
/-! A concrete recursion bound for the outer fixed-point dependencies, on both native domains. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Queries
open R5Z.Joint (Program)
variable {α β : Type} {q : Queries α} {N : Names α} {x y : α} {n : ℕ}

theorem gather (f : α → Option β) (xs : List α) :
    Program.gather f xs = xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x).bind (fun y => (Program.gather f xs).map (y :: ·)) = _
    rw [ih,List.mapM_cons]
    cases f x <;> cases xs.mapM f <;> rfl

def full (q : Queries α) (write : α → List β → β) : Program α β := ⟨q.calls,write⟩

theorem Step.enough (s : q.Step N) (write : α → List β → β) (h : Fixed N x) (b : q.width x < n) :
    ∃ v, (q.full write).eval n x = some v := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    have l : ∃ vs, (q.calls x).mapM ((q.full write).eval n) = some vs := by
      apply Table.map_all.mpr
      intro y m
      obtain ⟨k,_,e⟩ := s.descend h m
      exact ih k (by omega)
    obtain ⟨vs,e⟩ := l
    exact ⟨write x vs,Option.map_eq_some_iff.mpr ⟨vs,(gather _ _).trans e,rfl⟩⟩

/-- Partial inner writers can fail. The bound still suffices to settle the answer. -/
def run (q : Queries α) (write : α → List β → Option β) : ℕ → α → Option β :=
  Nat.rec (motive := fun _ => α → Option β) (fun _ => none)
    (fun _ recursor x => ((q.calls x).mapM recursor).bind (write x))

def resolve (q : Queries α) (write : α → List β → Option β) (x : α) :=
  q.run write (q.width x + 1) x

namespace Step
variable (s : q.Step N) (write : α → List β → Option β)
include s

theorem stable (h : Fixed N x) {m : ℕ} (b : q.width x < n) (a : q.width x < m) :
    q.run write n x = q.run write m x := by
  induction n generalizing m x with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change ((q.calls x).mapM (q.run write n)).bind (write x) =
        ((q.calls x).mapM (q.run write m)).bind (write x)
      apply congrArg (fun z : Option (List β) => z.bind (write x))
      apply Table.map_same
      intro y k
      obtain ⟨v,_,e⟩ := s.descend h k
      exact ih v (by omega) (by omega)

theorem unfold_resolve (h : Fixed N x) :
    q.resolve write x = ((q.calls x).mapM (q.resolve write)).bind (write x) := by
  change ((q.calls x).mapM (q.run write (q.width x))).bind (write x) = _
  apply congrArg (fun z : Option (List β) => z.bind (write x))
  apply Table.map_same
  intro y k
  obtain ⟨v,_,e⟩ := s.descend h k
  exact s.stable write v e (Nat.lt_succ_self _)

theorem unique (f : α → Option β) (e : ∀ x, Fixed N x → f x = ((q.calls x).mapM f).bind (write x))
    (h : Fixed N x) : q.resolve write x = f x := by
  suffices ∀ n, ∀ x, Fixed N x → q.width x < n → q.resolve write x = f x from
    this _ _ h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ b;omega
  | succ n ih =>
    intro x k b
    rw [s.unfold_resolve write k,e x k]
    apply congrArg (fun z : Option (List β) => z.bind (write x))
    apply Table.map_same
    intro y l
    obtain ⟨v,_,a⟩ := s.descend k l
    exact ih _ v (by omega)
end Step
end R5Z.Cantor.Queries
