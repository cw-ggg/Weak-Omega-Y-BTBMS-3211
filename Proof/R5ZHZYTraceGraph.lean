import R5ZHZYTraceReflect

/-! 用旧有序对存储整表。量化所有内部自然数得出的单值图也能在旧部取到。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second BoundedDef
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {T : Tab H r} {f : Rules r} {z : Old V}

namespace Job
variable (J : Job H r)

def Encodes (g : U) (T : Tab H r) :=
  ∀ w, Mem V w g ↔ Mem V w H.carrier ∧ ∃ i q x, J.Code w i q x ∧ T i q x

theorem store (t : Readable T) : ∃ g, J.Encodes g T := by
  let P := fun w : Old V => ∃ i q x, J.Code w.val i q x ∧ T i q x
  have d : Def V {old} P := by
    have p : Term {old} (old (V:=V)) := .inl rfl
    refine Def.any H.omega ?_
    intro i
    refine exOrd ?_
    intro X Γ π m q a
    refine exOld H ?_
    intro Y Δ ρ n x b
    exact Def.and (forget (J.code_small (w:=old ∘ π ∘ ρ) (q:=q ∘ ρ) (x:=x) i
      (.inl ((m.trans n).term p)) (.inl (n.term a)) (.inl b))) (t i (n.term a) b)
  obtain ⟨g,h,e⟩ := d.separate H H.carrier (fun x => (H.old _).mp x.property)
  refine ⟨g,fun w => ⟨fun l => ⟨h _ l,?_⟩,?_⟩⟩
  · exact (e ⟨w,(H.old _).mpr (h _ l)⟩).mp l
  exact fun ⟨m,q⟩ => (e ⟨w,(H.old _).mpr m⟩).mpr q

theorem decode {g : U} (a : J.Encodes g T) : J.read g = T := by
  funext i q x
  apply propext
  constructor
  · rintro ⟨w,m,p⟩
    obtain ⟨_,j,y,b,c,h⟩ := (a _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := J.single p c
    exact h
  intro h
  obtain ⟨w,p⟩ := J.space i q x
  exact ⟨_,(a _).mpr ⟨(H.old _).mp w.property,i,q,x,p,h⟩,p⟩
end Job

theorem pairs_outer (t : Readable T) {P : Num V → Old V → Prop}
    (p : Expressed T (Pairs H P)) : Def V (up {nat} old) (fun u => P u.1 u.2) := by
  have d := expressed_outer t p
  have n : Term {nat} (nat (V:=V)) := .inl rfl
  let a := n.fst (old (V:=V))
  let b := Term.snd {nat (V:=V)} (old (V:=V))
  have w : Def V (up {nat} old) (fun u => ∃ v,
      Graph.Pair (part V) v (OldInduction.old H u.1) u.2 ∧ Pairs H P v) := by
    refine exOld H ?_
    intro Y Δ π m x e
    refine (pair_old_def (H:=H) (x:=OldInduction.old H ∘ Prod.fst ∘ π) (y:=Prod.snd ∘ π)
      (z:=x) e (m.term a) (m.term b)).and (d.comp x ?_)
    rintro _ rfl
    exact e
  apply w.congr
  intro u
  constructor
  · rintro ⟨_,h,i,y,k,l⟩
    obtain ⟨e,rfl⟩ := k.injective h
    obtain rfl := OldInduction.old_inj H e
    exact l
  intro h
  obtain ⟨v,g⟩ := Image.pair H.model (OldInduction.old H u.1) u.2
  exact ⟨_,g,_,_,g,h⟩

theorem sequence (B : Base H) (t : Readable T) (sol : Solves f z T)
    {P : Num V → Old V → Prop} (p : Expressed T (Pairs H P))
    {d : Num V → Old V} (eq : ∀ n y, P n y ↔ d n = y) : R5WDescent.Admissible H d := by
  obtain ⟨g,h,e⟩ := B.sequence P (pairs_outer t p) (trace B t sol p)
    (fun n => ⟨d n,(eq _ _).mpr rfl,fun _ l => ((eq _ _).mp l).symm⟩)
  exact ⟨g,h,fun n y => (e n y).trans (eq n y)⟩
end R5ZHZYTrace
