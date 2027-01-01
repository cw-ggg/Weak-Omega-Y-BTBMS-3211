import R5ZCantorHeadCore
/-! Execute one head with an ordered directory shared by all the calls being compared. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.Face
open Reletter (indexTo)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Face α} {B : Face β} {N : Names α} {M : Names β}
variable {d : α} {x : β} {g f : α → Option β} {xs : List α} {ys : List β}


structure Output (A : Face α) (B : Face β) (g f : α → Option β) (d : α) (x : β) : Prop where
  real : B.real x
  names : (A.q.support d).mapM f = some (B.q.support x)
  commutes : (A.dense d).bind g = B.dense x

theorem Output.eval (b : B.Model M) (h : Output A B g f d x) :
    A.q.applyBlock (A.alphabet B g) f d = some x := by
  rw [applyBlock,h.names,Option.bind_some,alphabet,h.commutes]
  exact b.law.expand b.ready.toCorrect h.real

structure Route (A : Face α) (B : Face β) (g : α → Option β) (xs : List α)
    (ys : List β) (d : α) (x : β) : Prop where
  path : ∃ a b, A.rename (A.c.low xs) d = some a ∧ A.Fin a ∧ g a = some b ∧ B.real b ∧
    B.rename (B.c.high ys) b = some x ∧
    (A.q.support d).mapM (indexTo B.c xs) = some (B.q.support b)

variable (a : A.Model N) (b : B.Model M) (c : A.Core B g) (n : A.Natural B g)
include a b c n

theorem through (v : A.real d) (w : Table.Valid N.score xs) (m : A.q.support d ⊆ xs)
    (p : On N M f (A.q.support d)) (l : xs.mapM f = some ys) :
    ∃ x, Output A B g f d x ∧ Route A B g xs ys d x := by
  have t : On N N (A.c.low xs) (A.q.support d) := (Reletter.indexed a.ready.toCorrect w).sub m
  obtain ⟨e,i,o,u,s⟩ := a.law.numbered a.ready.toCorrect v w m
  obtain ⟨y,h,k,r⟩ := c.out _ ⟨o,u⟩
  have old : (A.q.support d).mapM (indexTo B.c xs) = some (B.q.support y) := by
    rw [← Table.map_same (f:=fun z => (A.c.low xs z).bind (A.c.moveSmall B.c))
      (fun _ j => Reletter.move_low a.ready.toCorrect B.c (m j)),← Table.map_bind,s,Option.bind_some,r]
  have fill : ∀ z ∈ A.q.support d, (indexTo B.c xs z).bind (B.c.high ys) = f z :=
    fun _ j => Reletter.refill b.ready.toCorrect l (m j)
  have up := ((Reletter.indexed b.ready.toCorrect w).sub m).after old p fill
  obtain ⟨x,z,q,dst⟩ := b.law.run y k _ up
  refine ⟨x,⟨q,?_,?_⟩,⟨e,y,i,⟨o,u⟩,h,k,z,old⟩⟩
  · rw [← Table.map_same fill,← Table.map_bind,old,Option.bind_some,dst]
  have a' : A.dense e = A.dense d := a.law.normal a.ready.toCorrect v t i
  have b' : B.dense x = B.dense y := b.law.normal b.ready.toCorrect k up z
  rw [← a',b']
  exact n _ ⟨o,u⟩ _ h
end R5Z.Cantor.Queries.Face
