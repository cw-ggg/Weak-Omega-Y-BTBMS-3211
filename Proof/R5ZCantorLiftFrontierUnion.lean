import R5ZCantorLiftFrontier
/-! Union of all matching initial segments for the same pair of functions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
variable {α β : Type} [LinearOrder α] [LinearOrder β]

def Domain (F : Face α) (G : Face β) (S : α → Prop) (T : β → Prop)
    (f : α → Option β) (g : β → Option α) (x : α) :=
  ∃ U V, Pair F G S T f g U V ∧ U x

variable {S U : α → Prop} {T V : β → Prop} {F : Face α} {G : Face β}
  {f : α → Option β} {g : β → Option α}

theorem domain_initial : Initial S (Domain F G S T f g) := by
  constructor
  · rintro _ ⟨_,_,p,i⟩;exact p.left.mem i
  rintro _ _ ⟨A,B,p,i⟩ v l
  exact ⟨A,B,p,p.left.lower i v l⟩

theorem domain_segment : Segment F G (Domain F G S T f g) (Domain G F T S g f) f := by
  constructor
  · rintro x ⟨A,B,p,i⟩
    obtain ⟨y,e,j,w⟩ := p.send.out x i
    exact ⟨y,e,⟨B,A,p.flip,j⟩,w⟩
  rintro x i z ⟨_,_,p,v⟩ l
  exact p.send.lt x (p.left.lower v (domain_initial.mem i) l) z v l

theorem domain_returns : Returns (Domain F G S T f g) f g := by
  rintro x ⟨_,_,p,i⟩;exact p.undo x i

theorem maximal : Pair F G S T f g (Domain F G S T f g) (Domain G F T S g f) :=
  ⟨domain_initial,domain_initial,domain_segment,domain_segment,domain_returns,domain_returns⟩

theorem first {S U : α → Prop} (wf : WellFounded ((· < ·) : Subtype S → Subtype S → Prop))
    (h : ¬ (∀ x, S x → U x)) : ∃ x, First S U x := by
  by_contra no
  apply h
  intro x i
  refine wf.induction (C:=fun z => U z.val) ⟨x,i⟩ ?_
  intro z ih
  by_contra q
  exact no ⟨z.val,z.property,q,fun w t e => ih ⟨w,t⟩ e⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
