import R5WChangesSearch

/-! Recover the first and every subsequent live mother from the same run. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open OneY.PairPTO.ACA Second R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : Nat}
  {P : Setup C H n K S} {g : U} {u e last : E} {x : Old V} {a : O H}

def Ticket (H : HeadData V) (a : O H) (z : Old V) := ∃ y, Issued H a y ∧ Mother H y z

theorem present (v : P.run g) (p : P.picked (view V g) e x) :
    (P.actual (view V g) e).member x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨d,h,rfl⟩ := P.picked_bad v p
  exact (h.2.1 ⊥).1

theorem survives (v : P.run g) (adj : Adjacent u e) (p : P.picked (view V g) u x) :
    (P.actual (view V g) e).member x := by
  apply (P.inter v e ⟨⟨u,adj.1⟩⟩ x).mpr
  intro j l
  rcases (adj.2 _ l).eq_or_lt with rfl|t
  · exact p
  exact (P.inter v _ ⟨⟨j,t⟩⟩ _).mp (present v p) j t

theorem retained (v : P.run g) (k : P.kept (view V g) a last) (l : e ≤ last) :
    P.kept (view V g) a e := by
  rcases l.eq_or_lt with rfl|h
  · exact k
  exact ((P.request v _ _).mp k).2.1 _ h

theorem enrolled (v : P.run g) (k : P.kept (view V g) a e) (t : Ticket H a x) :
    P.mother (view V g) e a x := by
  obtain ⟨y,t,i,atX⟩ := t
  obtain ⟨_,_,_,q,h,f,s⟩ := (P.request v _ _).mp k
  obtain rfl := issued_unique t h
  exact (f.2 i _).mp atX ▸ s i

/-- A selected record strictly above the first bad name cannot be a
preparation entry. The merge must have read a positive retained issue. -/
theorem higher (v : P.run g) (p : P.picked (view V g) e x) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    ∀ b, (P.actual (view V g) e).leastBad P.D b → b < (P.raw e).name x →
      ∃ a : O H, (P.raw e).name x = ↑a ∧ P.kept (view V g) a e := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro b low l
  rcases p with start|⟨a,k,h⟩
  · obtain ⟨_,seed,first⟩ := (P.prep_eq v e x).mp start
    by_cases h : e = P.first
    · subst e
      exact (l.ne ((P.seed v low).trans (seed rfl).symm)).elim
    obtain ⟨z,d,c,rfl⟩ := low.1
    have eq : (P.raw e).name (d ⊥) = b := (c.2.1 ⊥).2
    have bad : P.bad (P.base (view V g) e) (d ⊥) := by
      unfold Setup.bad
      rw [(P.same_fibre _ e _ (fun t => (h t).elim)).1]
      exact ⟨d,⟨c.1,fun j => ⟨(c.2.1 j).1,((c.2.1 j).2.trans eq.symm)⟩,c.2.2⟩,rfl⟩
    exact (l.not_ge ((first h _ bad).trans_eq eq)).elim
  exact ⟨a,(P.hit_bad_name h).1,k⟩
end R5WChanges
