import R5ZCantorSiteBatch
/-! Transfer the single-letter obligations from real heads to arbitrary supplied trees. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.Site
open Named (heads values Admissible books Books Respect Undo Equivalent Before)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {d e : α} {x y : β}
variable {f : α → Option β} {g : BlockMap α β} {t : Named β β}

def Empty (A : Site α) (B : Site β) := ∀ f, A.c.move B.c f A.empty = some B.empty

variable (a : A.Source N S H) (b : B.Source M T J) (p : A.Support S) (q : B.Support T)
variable (i : B.Graft M T J) (j : A.Empty B) (z : BlockLaw A.q N H B.q M J g)
include a b p q i j z

theorem place (v : S d) (h : On N M f (A.q.support d))
    (k : A.direct B g f (A.size d) (A.tree d) = some t)
    (r : Sent A N B M g f (A.size d) [d] [t]) :
    let u := B.pack (A.size d) t
    T u ∧ B.tree u = t ∧ ∀ y ∈ B.q.support u, ∃ x ∈ A.q.support d, f x = some y := by
  have l := a.data p (ds:=[d]) (n:=A.size d) (by simp [v]) (by simp)
  have m := l.sent z (f:=f) (by simpa using h) r.paired
  have c := Named.covers b.ready r.good.toInput
  have w : ∀ e ∈ heads t, J e := by
    intro e u
    exact m.1 _ ((c.high e).mpr (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,u⟩))
  obtain ⟨s,o⟩ := i _ ((a.one _ v).out (j f) k) w _ r.good
  refine ⟨s,o,?_⟩
  intro y u
  have x' : y ∈ B.spread (books B.c (A.size d) [t]) := by
    rw [spread,List.mem_append,c.old]
    have f' := (q _ s _).mp u
    rw [o] at f'
    rcases f' with e|⟨h,b',p'⟩
    · exact .inl (by simpa using e)
    exact .inr (List.mem_flatMap.mpr ⟨_,(c.high h).mpr (by simpa using b'),p'⟩)
  simpa using m.2 y x'

theorem realize (v : S d) (h : On N M f (A.q.support d)) :
    ∃ y, A.q.applyBlock (A.letter B g) f d = some y ∧ T y ∧
      A.direct B g f (A.size d) (A.tree d) = some (B.tree y) ∧
      ∀ u ∈ B.q.support y, ∃ t ∈ A.q.support d, f t = some u := by
  obtain ⟨t,k,r⟩ := one_sent a b p z v h
  obtain ⟨s,o,l⟩ := place a b p q i j z v h k r
  exact ⟨_,by rw [a.apply_on p v h,k,Option.map_some],s,by rw [o];exact k,l⟩

theorem law : BlockLaw A.q N S B.q M T (A.letter B g) := by
  constructor
  · intro d v f h
    obtain ⟨y,e,u,_,l⟩ := realize a b p q i j z v h
    exact ⟨_,e,u,l⟩
  intro d e v w l f h u t k r
  obtain ⟨_,o,s,m,_⟩ := realize a b p q i j z v (h.sub (fun _ y => List.mem_append_left _ y))
  obtain ⟨_,o',s',m',_⟩ := realize a b p q i j z w (h.sub (fun _ y => List.mem_append_right _ y))
  obtain rfl := Option.some.inj (k.symm.trans o)
  obtain rfl := Option.some.inj (r.symm.trans o')
  exact (b.order _ _ s s').mpr (compare a b p z v w l h m m')
end R5Z.Cantor.Queries.Site
