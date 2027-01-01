import R5ZCantorLiftLand
/-! Reassemble the actual recursive step, including reverse execution.
    Its side conditions refer only to one transfer of previously solved heads. -/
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

def Preserves (A : LiftRun α) (D : LiftRun β) (P : α → Prop) (f : α → Option β) :=
  ∀ x, P x → ∀ y, f x = some y → A.stable x = D.stable y

structure Prior (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (n : ℕ) (f : α → Option β) (g : β → Option α) : Prop where
  seg : Segment F G (A.Level F n) (D.Level G n) f
  ret : Returns (A.Level F n) f g
  st : A.Preserves D (A.Level F n) f
  sq : A.Square D (A.Level F n) f

structure Pass (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (S : α → Prop) (T : β → Prop)
    (P : α → Prop) (Q : β → Prop) (f : α → Option β) : Prop extends Align A D F G N M S T P Q f where
  lt : AcrossLT A D F G N S P f
  prior : ∀ b w, Piece A F N S P b w → ∀ c v, A.transfer D f b w = some (c,v) →
    ∀ j, D.Calls c v j → Q j
  self : ∀ b w, Piece A F N S P b w → ∀ c v, A.transfer D f b w = some (c,v) →
    (SelfWord A F b w ↔ SelfWord D G c v)

omit [LinearOrder α] [LinearOrder β] in
theorem Declines.apply (a : A.Declines F.Fin) (p : F.Fin x) (t : A.stable x = false)
    (u : A.raise x = some (b,w)) (e : A.transfer D (A.head D r) b w = some (c,v))
    (l : D.lower c v = some y) : A.head D r x = some y := by
  rw [a.equation D r p,step,if_neg (by simp [t]),u,Option.bind_some,act,e]
  exact l

theorem join (a : Rules A F N S) (d : Rules D G M T) (t : A.Prepares D F.Fin)
    (z : Pass A D F G N M S T (A.Level F n) (D.Level G n) (A.head D r))
    (k : Prior A D F G n (A.head D r) (D.head A s))
    (i : A.Level F (n+1) x) (j : A.stable x = false) (u : A.raise x = some (b,w)) :
    ∃ y c v, A.head D r x = some y ∧ D.Level G (n+1) y ∧ Tracks F G x y ∧
      D.head A s y = some x ∧ D.stable y = false ∧
      A.transfer D (A.head D r) b w = some (c,v) ∧ D.raise y = some (c,v) := by
  have p := a.piece i u
  obtain ⟨c,v,e,_⟩ := z.toAlign.move t i.fin u p
  obtain ⟨y,h,o⟩ := land a d z.toAlign z.lt k.sq i u e
  have neg : D.stable y = false := by
    by_contra! bad
    have back := (a.self _ i.fin.1 _ _ u).mpr ((z.self _ _ p _ _ e).mpr
      ((d.self _ h _ _ o).mp (by simpa using bad)))
    simp [j] at back
  obtain ⟨m,l⟩ := z.toAlign.tracks p e i.fin h (a.uses _ i.fin.1 _ _ u) (d.uses _ h _ _ o)
  have q := level_succ.mpr ⟨m,.inr ⟨c,v,o,z.prior _ _ p _ _ e⟩⟩
  exact ⟨_,_,_,a.declines.apply i.fin j u e (d.lower _ h _ _ o),q,l,
    d.declines.apply m neg o (z.toAlign.back p e k.ret) (a.lower _ i.fin.1 _ _ u),neg,e,o⟩
end R5Z.Cantor.Queries.LiftRun
