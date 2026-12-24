import R5WLimitsFusion

/-! The selection in each individual fibre is a set in the head. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

/-- A bounded induction invariant. No family of sets of selections is required. -/
def FixedRows (P : Setup C H n K S) (g : U) (e : E) :=
  ∀ x, P.picked (view V g) e x → ∃ s : Old V, ∀ y,
    Mem (part V) y s ↔ P.picked (view V g) e y ∧ (P.raw e).name y = (P.raw e).name x

theorem fixed_def (P : Setup C H n K S) (g : U) : Def V {C.code} (FixedRows P g) := by
  have t : Term {C.code} C.code := .inl rfl
  refine allOld H ?_
  intro X Γ e m x u
  refine (P.picked_def (known_view (Term.const g)) (e := e) (x := x) (m.term t) u).imp (exOld H ?_)
  intro Y Δ π l s p
  refine allOld H ?_
  intro Z Θ ρ r y q
  have i := (m.trans (l.trans r)).term t
  have field : Field Θ (P.raw ∘ e ∘ π ∘ ρ) :=
    (show Field {C.code} P.raw from ⟨P.data.member,P.data.label,P.data.less⟩).comp (e ∘ π ∘ ρ)
      (by rintro _ rfl; exact i)
  have a := field.name (x := x ∘ π ∘ ρ) ((l.trans r).term u)
  have b := field.name (x := y) q
  exact (Def.mem q (r.term p)).iff
    ((P.picked_def (known_view (Term.const g)) (e := e ∘ π ∘ ρ) (x := y) i q).and
      ((a.bind (bounded H) b).congr fun _ => (strict_tag H).injective.eq_iff))

theorem value_set {d : Num V → Old V} (a : Admissible H d) :
    ∃ s : Old V, ∀ y, Mem (part V) y s ↔ ∃ i, d i = y := by
  obtain ⟨g,r⟩ := a
  obtain ⟨u,h⟩ := PairLex.unionSet H.model g
  obtain ⟨b,l⟩ := PairLex.unionSet H.model u
  let q := Formula.ex 7 (Graph.entry 6 7 0)
  have m : Matrix false q := .exists' _ rfl (Pure.entry_matrix _ _ _)
  have fr : ¬ q.free false 2 := by
    have := Pure.entry_slots 6 7 0 2
    simp only [q,free,forall_const]
    grind
  obtain ⟨s,t⟩ := H.model.separate q m fr (update (fun _ => b) 6 g) (fun _ _ => False)
  simp (disch := decide) only [q,Graph.entry_real,Real,update_self,update_of_ne] at t
  refine ⟨s,fun y => ?_⟩
  rw [t]
  constructor
  · rintro ⟨_,j,a⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H j (r.1.domain a)
    exact ⟨i,(r.2 _ _).mp a⟩
  rintro ⟨i,rfl⟩
  have a := (r.2 i _).mpr rfl
  refine ⟨?_,_,a⟩
  obtain ⟨w,mw,p⟩ := a
  obtain ⟨z,mz,m⟩ := p.coords.mpr (.inr (rfl : d i = d i))
  exact (l _).mpr ⟨z,(h _).mpr ⟨_,mw,mz⟩,m⟩

theorem fixed (run : P.run g) (e : E)
    (priority : OnSquares M (fun x y => P.p.rank x ≤ P.p.rank y))
    (localEdge : ∀ x, P.picked (view V g) e x →
      OnSquares M (Edge (P.actual (view V g) e) ((P.raw e).name x))) : FixedRows P g e := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let W := view V g
  let T := P.actual W
  intro x px
  let a := (P.raw e).name x
  have ok := P.picked_bad run px
  obtain ⟨v,c,_⟩ := ok
  let w := Sheet.fixed ((P.table g).pool a)
  obtain ⟨d,r,eq,_,_,step,_⟩ := w.column P.names P.h P.p e P.D P.adm ⟨v,c⟩
  have l := bad_edges M P.names P.h w e (localEdge x px) P.D P.adm
  obtain ⟨s,t⟩ := value_set (compress P.names P.h P.p l priority r step)
  obtain ⟨β,_,_,_,least⟩ := (P.table g).first P.h P.D P.adm
  have picked : P.picked W = Taken P.D P.p P.A T β (P.kept W) := P.taken (β := β) run least
  have tag (b) (y) (o : Occurs P.D P.p P.A (T e) b y) : (P.raw e).name y = b := by
    obtain ⟨z,r,rfl⟩ := hit_bad P.h P.p _ _ _ P.D o
    exact (r.2.1 ⊥).2
  rw [show P.picked (view V g) = _ from picked] at px ⊢
  refine ⟨s,fun y => ?_⟩
  rw [t]
  constructor
  · rintro ⟨i,rfl⟩
    have o : Occurs P.D P.p P.A (T e) a (d i) := ⟨i,(eq _ _).mpr rfl⟩
    refine ⟨?_,tag _ _ o⟩
    rcases px with b|⟨z,k,b⟩
    · exact .inl ((show a = β e from tag _ _ b) ▸ o)
    exact .inr ⟨z,k,(show a = ↑z from tag _ _ b) ▸ o⟩
  rintro ⟨py,ny⟩
  have o : Occurs P.D P.p P.A (T e) a y := by
    rcases py with b|⟨z,_,b⟩
    · exact (show β e = a from (tag _ _ b).symm.trans ny) ▸ b
    exact (show (↑z : Label H) = a from (tag _ _ b).symm.trans ny) ▸ b
  obtain ⟨i,j⟩ := o
  exact ⟨i,(eq _ _).mp j⟩
end R5WLimits
