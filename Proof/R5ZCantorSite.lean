import R5ZCantorQueryFirst
import R5ZCantorTreeExchange
/-! An actual single letter has one root and an empty outer tail. The bounds
    below count original letters on each side separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries
open Named (height heads values Admissible Before Ordered mapAt)

structure Site (α : Type) where
  q : Queries α
  c : Codec α
  empty : α
  tree : α → Named α α
  pack : ℕ → Named α α → α
  size : α → ℕ

namespace Site
variable {α β : Type} {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {d e : α} {s : Named α α}

def Single (A : Site α) (s : Named α α) := ∃ h t, s = .node h t (.tail A.empty)

structure Source [LinearOrder α] (A : Site α) (N : Names α) (S H : α → Prop) : Prop where
  ready : A.c.Ready N
  raw : Named.RawOrder N
  one : ∀ d, S d → A.Single (A.tree d)
  good : ∀ d, S d → Admissible N (A.size d) [A.tree d]
  real : ∀ d, S d → ∀ h ∈ heads (A.tree d), H h
  recover : ∀ d, S d → ∀ n, height (A.tree d) ≤ n → A.pack n (A.tree d) = d
  order : ∀ d e, S d → S e → (d < e ↔ Before (A.tree d) (A.tree e))

def Support [LinearOrder α] (A : Site α) (S : α → Prop) :=
  ∀ d, S d → ∀ x, x ∈ A.q.support d ↔ x ∈ A.c.directory (values (A.tree d)) ∨
    ∃ h ∈ heads (A.tree d), x ∈ A.q.support h

def Graft [LinearOrder α] (A : Site α) (N : Names α) (S H : α → Prop) :=
  ∀ s, A.Single s → (∀ h ∈ heads s, H h) → ∀ n, Admissible N n [s] →
    S (A.pack n s) ∧ A.tree (A.pack n s) = s

def direct (A : Site α) (B : Site β) (g : BlockMap α β) (f : α → Option β) (n : ℕ) :=
  mapAt (A.q.applyBlock g f) (A.c.move B.c f) n

def letter [LinearOrder α] (A : Site α) (B : Site β) (g : BlockMap α β) : BlockMap α β :=
  fun d ys => (A.direct B g (fun x => ((A.q.support d).zip ys).lookup x) (A.size d) (A.tree d)).map
    (B.pack (A.size d))

variable {f k : α → Option β} {g : BlockMap α β}

theorem restricted {x : α} (C : Codec α) (D : Codec β)
    (eq : ∀ y ∈ leaves (C.read x).term, f y = k y) : C.move D f x = C.move D k x := by
  have e {u v : α → Option β} (m : ∀ y ∈ leaves (C.read x).term, u y = v y)
      {b : β} (p : C.move D u x = some b) : C.move D v x = some b := by
    obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp p
    have l : Across (fun y t => v y = some t) (C.read x).term z.term :=
      (Across.change h).refineGraph fun y i t a => (m y i).symm.trans a
    have w := l.execute (fun _ _ a => a) (C.read x).bound
    unfold changeNames at h
    split at h
    · contradiction
    next p =>
      obtain rfl := Option.some.inj h
      unfold Codec.move changeNames
      split
      · next r => rw [w] at r;contradiction
      next r =>
        have q := Option.some.inj (r.symm.trans w)
        cases q
        rfl
  apply Option.ext
  intro b
  exact ⟨e eq,e (fun _ l => (eq _ l).symm)⟩

theorem direct_same {n m : ℕ} (l : height s ≤ n) (u : height s ≤ m)
    (hi : ∀ h ∈ heads s, ∀ x ∈ A.q.support h, f x = k x)
    (lo : ∀ a ∈ values s, ∀ x ∈ leaves (A.c.read a).term, f x = k x) :
    A.direct B g f n s = A.direct B g k m s := by
  induction s generalizing n m with
  | tail x =>
    change 1 ≤ n at l
    change 1 ≤ m at u
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        change (A.c.move B.c f x).map Named.tail = (A.c.move B.c k x).map Named.tail
        rw [restricted A.c B.c (lo x List.mem_cons_self)]
  | node h a b ia ib =>
    change max (height a) (height b) + 1 ≤ n at l
    change max (height a) (height b) + 1 ≤ m at u
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have i := ia (n:=n) (m:=m) (by omega) (by omega)
          (fun x p => hi x (.tail _ (List.mem_append_left _ p)))
          (fun x p => lo x (List.mem_append_left _ p))
        have j := ib (n:=n) (m:=m) (by omega) (by omega)
          (fun x p => hi x (.tail _ (List.mem_append_right _ p)))
          (fun x p => lo x (List.mem_append_right _ p))
        have h' : A.q.applyBlock g f h = A.q.applyBlock g k h := by
          unfold applyBlock;rw [Table.map_same (hi _ List.mem_cons_self)]
        change Named.mapStep (A.q.applyBlock g f) (A.c.move B.c f) (A.direct B g f n) (.node h a b) =
          Named.mapStep (A.q.applyBlock g k) (A.c.move B.c k) (A.direct B g k m) (.node h a b)
        rw [Named.mapStep,Named.mapStep,h',i,j]
end Site
end R5Z.Cantor.Queries
