import R5ZCantorLiftJoin
/-! One induction step for every head at the same depth. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}
variable {r : α → Option β} {s : β → Option α}

structure Done (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (m : ℕ) (f : α → Option β) (g : β → Option α) (x : α) (y : β) : Prop where
  target : D.Level G m y
  names : Tracks F G x y
  back : g y = some x
  st : A.stable x = D.stable y
  square : ∀ b w, A.raise x = some (b,w) →
    ∃ c v, A.transfer D f b w = some (c,v) ∧ D.raise y = some (c,v)

theorem extend (a : Rules A F N S) (d : Rules D G M T) (t : A.Prepares D F.Fin)
    (z : Pass A D F G N M S T (A.Level F n) (D.Level G n) (A.head D r))
    (k : Prior A D F G n (A.head D r) (D.head A s))
    (i : A.Level F (n+1) x) : ∃ y, A.head D r x = some y ∧
      Done A D F G (n+1) (A.head D r) (D.head A s) x y := by
  cases j : A.stable x with
  | true =>
    have p : A.Level F n x := Level.stable i.fin j
    obtain ⟨y,m,l,o⟩ := k.seg.out x p
    exact ⟨_,m,l.next,o,k.ret _ p _ m,k.st _ p _ m,k.sq _ p _ m⟩
  | false =>
    obtain ⟨_,_,u⟩ := a.total i.fin
    obtain ⟨y,c,v,m,l,o,bk,h,e,q⟩ := join a d t z k i j u
    refine ⟨_,m,l,o,bk,j.trans h.symm,?_⟩
    intro b' w' u'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u'.symm.trans u))
    exact ⟨_,_,e,q⟩

theorem next_level (a : Rules A F N S) (d : Rules D G M T) (t : A.Prepares D F.Fin)
    (z : Pass A D F G N M S T (A.Level F n) (D.Level G n) (A.head D r))
    (k : Prior A D F G n (A.head D r) (D.head A s)) :
    Prior A D F G (n+1) (A.head D r) (D.head A s) := by
  have doneAt : ∀ x, A.Level F (n+1) x → ∀ y, A.head D r x = some y →
      Done A D F G (n+1) (A.head D r) (D.head A s) x y := by
    intro x i y e
    obtain ⟨_,m,l⟩ := extend a d t z k i
    obtain rfl := Option.some.inj (m.symm.trans e)
    exact l
  have sq : Square A D (A.Level F (n+1)) (A.head D r) := fun _ i _ e => (doneAt _ i _ e).square
  refine ⟨⟨?_,?_⟩,fun _ i _ e => (doneAt _ i _ e).back,fun _ i _ e => (doneAt _ i _ e).st,sq⟩
  · intro x i
    obtain ⟨_,m,l⟩ := extend a d t z k i
    exact ⟨_,m,l.target,l.names⟩
  intro x i x' i' h y y' e e'
  exact compare_at a d z.lt sq i (doneAt _ i _ e).target.fin.1 e i' (doneAt _ i' _ e').target.fin.1 e' h
end R5Z.Cantor.Queries.LiftRun
