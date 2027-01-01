import R5ZCantorLiftHull
/-! Reindexing a restricted layer and extracting its actual transfer data. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α : Type} [LinearOrder α] {A : LiftRun α} {F : Face α} {N : Names α}
variable {U S : α → Prop} {x : α} {n : ℕ} {b : Books α α} {w : List α}

theorem Basis.closed (a : Basis A F N U) (t : Rules A F N S) (n : ℕ) :
    Invariant F N (A.Layer F U n) := by
  induction n with
  | zero => exact a.inv
  | succ n ih =>
    intro x i k p y e j
    rcases layer_succ.mp i with u|⟨v,h,b,w,q,l⟩
    · exact Layer.of_mem (a.inv _ u k p _ e j)
    have st := (t.stable _ v k p _ e).symm.trans h
    obtain ⟨c,r,_,g⟩ := t.run _ v k p _ e _ _ q
    refine layer_succ.mpr (.inr ⟨j,st,_,_,r,?_⟩)
    rintro z (m|m)
    · obtain ⟨x',w',o⟩ := Table.memberRight (Table.map_iff.mp g) m
      have sub : F.q.support x' ⊆ F.q.support x :=
        fun _ i => (t.uses _ v.1 _ _ q _).mpr (.inr ⟨_,w',i⟩)
      exact ih _ (l _ (.inl w')) k (p.sub sub) _ o (t.declines.drop _ j st _ _ r _ (.inl m)).1
    exact l z (.inr m)

theorem Basis.piece (a : Basis A F N U) (t : Rules A F N S) (i : A.Layer F U (n+1) x)
    (e : A.raise x = some (b,w)) : Piece A F N S (A.Layer F U n) b w := by
  have v := a.level i
  have r := t.piece v e
  refine ⟨r.cover,r.low,?_⟩
  cases s : A.stable x with
  | false => exact a.calls i s e
  | true =>
    have u := i.mem s
    obtain ⟨d,j,h,f⟩ := t.point_info (a.stable _ u)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    have z : U d := a.inv _ u _ (Reletter.indexed t.model.ready.toCorrect
      (t.model.law.valid _ v.fin.1)) _ j f.fin
    intro y o
    have m : y = d := by simpa [Calls,(t.single d f.fin.1).2,Named.heads] using o
    exact m.symm ▸ Layer.of_mem z

theorem Basis.hull_inv (a : Basis A F N U) (t : Rules A F N S) : Invariant F N (A.Hull F U) := by
  rintro x ⟨n,i⟩ k p y e j
  exact ⟨n,a.closed t n _ i k p _ e j⟩

theorem Basis.fin (a : Basis A F N U) (i : A.Hull F U x) : F.Fin x := by
  obtain ⟨n,l⟩ := i
  exact (a.level l).fin
end R5Z.Cantor.Queries.LiftRun
