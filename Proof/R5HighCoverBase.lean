import R5HighPriceOrder
import R5HighRootZero
import R5HighUpTrace

/-! 旧部的有限图界和局部收集。只用可构造史中实际给出的估值域。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HullTriangle HullClosure R5WArrivals R5WFreeze
open R5HighFuse (Base)
open BoundedDef
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {c : Y → U} (B : Base H)

include B in
theorem finite_bound (u : Old V) :
    ∃ s : Old V, ∀ g : Old V, ∀ k : Num V, Graph.OnDomain (part V) g (OldInduction.old H k) →
      (∀ x y, Graph.Entry (part V) g x y → Mem (part V) y u) → Mem (part V) g s := by
  obtain ⟨q,h⟩ := B.above u
  obtain ⟨d,_,row,_⟩ := early_defines H B.vl (R5HighFuse.Base.idx q)
  refine ⟨d,fun g k dom val => (row.1.1 _).mpr ⟨_,?_,dom,?_⟩⟩
  · exact fun w p => H.omega_head.2 w p _ ((H.numbers _).mp k.property)
  exact fun x y l => B.trans q u h y (val x y l)

include B in
theorem collect {P : Old V → Old V → Prop} (p : Def V (up {old} old) (fun z => P z.1 z.2)) (b : Old V) :
    ∃ u : Old V, ∀ x, Mem (part V) x b → (∃ z, P x z) → ∃ z, Mem (part V) z u ∧ P x z := by
  let Q := fun x q => (∃ z, P x z) → ∃ z, Mem (part V) z (B.level q) ∧ P x z
  have t : Def V (up {old} label) (fun z => Q z.1 z.2) := by
    have v : Def V (up (up {old (V:=V)} (label (H:=H))) old) (fun z => P z.1.1 z.2) := by
      apply p.comp (fun z : (Old V × Cut H) × Old V => (z.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = old := hj
      exact ((show Term {old} (old (V:=V)) from .inl rfl).fst label).fst old
    exact (v.ex (olds H)).imp (((B.inside (q:=fun z => z.1.2) (x:=Prod.snd)
      (Term.snd _ _) ((Term.snd _ _).fst _)).and v).ex (olds H))
  have total (x : Old V) (_ : Mem (part V) x b) : ∃ q, Q x q := by
    by_cases e : ∃ z, P x z
    · obtain ⟨z,l⟩ := e
      obtain ⟨q,m⟩ := B.above z
      exact ⟨q,fun _ => ⟨_,m,l⟩⟩
    exact ⟨(B.above x).choose,fun h => (e h).elim⟩
  obtain ⟨q,h⟩ := B.single b Q t total (by
    intro x i j le v hit
    obtain ⟨z,m,l⟩ := v hit
    exact ⟨z,B.mono le m,l⟩)
  exact ⟨B.level q,h⟩

include B
theorem gather (a : SortCode H c) : Gather V {c} := by
  intro b P p
  obtain ⟨_,r⟩ := a.range
  let Q := fun x z : Old V => ∃ y, c y = x.val ∧ P (y,z)
  have q : BoundedDef.Def V (up {old} old) (fun v => Q v.1 v.2) := by
    have x : BoundedDef.Term {old} (old (V := V)) := .inl rfl
    refine BoundedDef.Def.ex (S := fun w : (Old V × Old V) × Y => c w.2 = w.1.1.val ∧ P (w.2,w.1.2)) ?_ r.2
    refine (BoundedDef.Def.eq (BoundedDef.Term.snd _ _) ((x.fst old).fst c)).and ?_
    apply p.comp (fun w : (Old V × Old V) × Y => (w.2,w.1.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (BoundedDef.Term.snd _ _).fst _
    obtain rfl : j = c := hj
    exact BoundedDef.Term.snd _ _
  obtain ⟨u,get⟩ := collect B (P := Q) q b
  refine ⟨u,?_⟩
  rintro y m ⟨z,h⟩
  obtain ⟨w,mw,t,e,l⟩ := get ⟨_,a.head y⟩ (m c rfl) ⟨z,y,rfl,h⟩
  obtain rfl := a.inj e
  exact ⟨_,mw,l⟩

theorem extend (a : Gather V Γ)
    (r : SortCode H c) : Gather V (up Γ c) := by
  intro b P p
  let Q := fun w : X × Old V => ∀ y, Mem V (c y) b.val → (∃ z, P ((w.1,y),z)) →
    ∃ z, Mem (part V) z w.2 ∧ P ((w.1,y),z)
  have q : BoundedDef.Def V (up Γ old) Q := by
    have test : BoundedDef.Def V (up (up (up Γ (old (V := V))) c) old) (fun z => P ((z.1.1.1,z.1.2),z.2)) := by
      apply p.comp (fun z : ((X × Old V) × Y) × Old V => ((z.1.1.1,z.1.2),z.2))
      rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
      · exact BoundedDef.Term.snd _ _
      · exact (BoundedDef.Term.snd _ _).fst _
      exact (((show BoundedDef.Term Γ j.val from .inl j.property).fst old).fst c).fst old
    obtain ⟨_,w⟩ := r.range
    have m := BoundedDef.Def.mem (V := V) (BoundedDef.Term.snd (up Γ (old (V := V))) c) (BoundedDef.Term.const b.val)
    exact (m.imp ((test.ex (BoundedDef.olds H)).imp
      (((BoundedDef.Def.mem (BoundedDef.Term.snd _ _) (((BoundedDef.Term.snd Γ old).fst c).fst old)).and test).ex
        (BoundedDef.olds H)))).all w.2
  obtain ⟨u,get⟩ := a b Q q
  obtain ⟨v,mv⟩ := PairLex.unionSet H.model u
  refine ⟨v,?_⟩
  rintro ⟨x,y⟩ h hit
  have cur : BoundedDef.Def V (up {c} old) (fun z => P ((x,z.1),z.2)) := by
    apply p.comp (fun z : Y × Old V => ((x,z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
    · exact BoundedDef.Term.snd _ _
    · exact (show BoundedDef.Term {c} c from .inl rfl).fst old
    exact BoundedDef.Term.const (j.val x)
  obtain ⟨s,k⟩ := gather B r b _ cur
  obtain ⟨t,mt,l⟩ := get x (fun f hf => h _ (.inr ⟨⟨f,hf⟩,rfl⟩))
    ⟨s,fun i m => k i (by rintro _ rfl; exact m)⟩
  obtain ⟨z,mz,hz⟩ := l y (h _ (.inl rfl)) hit
  exact ⟨_,(mv _).mpr ⟨_,mt,mz⟩,hz⟩

omit B in
theorem restrict {P : Old V → Old V → Prop}
    (t : Test H (up {old} old) (fun z => P z.1 z.2)) (b : Old V) :
    ∃ r, ∀ x y, Graph.Entry (part V) r x y ↔ Mem (part V) x b ∧ Mem (part V) y b ∧ P x y := by
  obtain ⟨w,d,q⟩ := t.approx b
  obtain ⟨g,k⟩ := R5HighRoot.restrict (P := fun x y => w (x,y)) d b
  refine ⟨g,fun x y => (k _ _).trans (and_congr_right fun u => and_congr_right fun v => ?_)⟩
  apply q
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact v
  obtain rfl : j = old := h
  exact u
end R5HighCover
