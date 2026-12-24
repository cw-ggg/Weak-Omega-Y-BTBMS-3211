import R5WFreezeSquares
import R5WLimitsChart

/-! Closure of local tests under quantification by collection of witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  {c : Y → U}

def Box (Γ : Set (X → U)) (b : Old V) (x : X) := ∀ f ∈ Γ, Mem V (f x) b.val

structure SortCode (H : HeadData V) (c : Y → U) : Prop where
  range : ∃ s, Bound H s c
  head : ∀ y, V 9 (c y) (c y)
  inj : Injective c

theorem objects (H : HeadData V) : SortCode H (old (V := V)) :=
  ⟨⟨_,olds H⟩,fun y => y.property,Subtype.val_injective⟩
theorem nums (H : HeadData V) : SortCode H (nat (V := V)) :=
  ⟨⟨_,numbers H⟩,fun y => (OldInduction.old H y).property,Subtype.val_injective⟩
theorem ords (H : HeadData V) : SortCode H (mark (H := H)) :=
  ⟨⟨_,R5WFreeze.Safe.marks H⟩,fun y => (HeadClock.obj H y).property,HullTriangle.mark_inj⟩

def Gather (V : ℕ → U → U → Prop) (Γ : Set (X → U)) :=
  ∀ (b : Old V) (P : X × Old V → Prop), BoundedDef.Def V (up Γ (old (V := V))) P →
    ∃ u : Old V, ∀ x, Box Γ b x → (∃ z, P (x,z)) → ∃ z, Mem (part V) z u ∧ P (x,z)

theorem gather (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData)
    (a : SortCode M.toHeadData c) : Gather V {c} := by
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
  obtain ⟨u,get⟩ := collectOld M names (P := Q) q b
  refine ⟨u,?_⟩
  rintro y m ⟨z,h⟩
  obtain ⟨w,mw,t,e,l⟩ := get ⟨_,a.head y⟩ (m c rfl) ⟨z,y,rfl,h⟩
  obtain rfl := a.inj e
  exact ⟨_,mw,l⟩

theorem Gather.extend (a : Gather V Γ) (M : Thin.Model true (n+1) V)
    (names : BareRun.Named M.toHeadData) (r : SortCode M.toHeadData c) : Gather V (up Γ c) := by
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
    exact (m.imp ((test.ex (BoundedDef.olds M.toHeadData)).imp
      (((BoundedDef.Def.mem (BoundedDef.Term.snd _ _) (((BoundedDef.Term.snd Γ old).fst c).fst old)).and test).ex
        (BoundedDef.olds M.toHeadData)))).all w.2
  obtain ⟨u,get⟩ := a b Q q
  obtain ⟨v,mv⟩ := PairLex.unionSet M.model u
  refine ⟨v,?_⟩
  rintro ⟨x,y⟩ h hit
  have cur : BoundedDef.Def V (up {c} old) (fun z => P ((x,z.1),z.2)) := by
    apply p.comp (fun z : Y × Old V => ((x,z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
    · exact BoundedDef.Term.snd _ _
    · exact (show BoundedDef.Term {c} c from .inl rfl).fst old
    exact BoundedDef.Term.const (j.val x)
  obtain ⟨s,k⟩ := gather M names r b _ cur
  obtain ⟨t,mt,l⟩ := get x (fun f hf => h _ (.inr ⟨⟨f,hf⟩,rfl⟩))
    ⟨s,fun i m => k i (by rintro _ rfl; exact m)⟩
  obtain ⟨z,mz,hz⟩ := l y (h _ (.inl rfl)) hit
  exact ⟨_,(mv _).mpr ⟨_,mt,mz⟩,hz⟩

structure Test (H : HeadData V) (Γ : Set (X → U)) (P : X → Prop) : Prop where
  read : BoundedDef.Def V Γ P
  approx : ∀ b : Old V, ∃ Q, Def H Γ Q ∧ ∀ x, Box Γ b x → (Q x ↔ P x)

namespace Test
variable {P Q : X → Prop}
theorem ofDef (d : Def H Γ P) : Test H Γ P := ⟨d.forget,fun _ => ⟨P,d,fun _ _ => Iff.rfl⟩⟩
theorem congr (p : Test H Γ P) (e : ∀ x, P x ↔ Q x) : Test H Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem neg (p : Test H Γ P) : Test H Γ (fun x => ¬ P x) := by
  refine ⟨p.read.neg,fun b => ?_⟩
  obtain ⟨_,d,h⟩ := p.approx b
  exact ⟨_,d.neg,fun x m => not_congr (h x m)⟩

theorem and (p : Test H Γ P) (q : Test H Γ Q) : Test H Γ (fun x => P x ∧ Q x) := by
  refine ⟨p.read.and q.read,fun b => ?_⟩
  obtain ⟨_,d,h⟩ := p.approx b
  obtain ⟨_,e,k⟩ := q.approx b
  exact ⟨_,d.and e,fun x m => and_congr (h x m) (k x m)⟩

theorem imp (p : Test H Γ P) (q : Test H Γ Q) : Test H Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem or (p : Test H Γ P) (q : Test H Γ Q) : Test H Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem comp (p : Test H Γ P) (π : Y → X) (m : ∀ f ∈ Γ, f ∘ π ∈ Δ) : Test H Δ (P ∘ π) := by
  refine ⟨p.read.comp π (fun f l => .inl (m f l)),fun b => ?_⟩
  obtain ⟨_,d,h⟩ := p.approx b
  exact ⟨_,d.comp π (fun f l => .inl (m f l)),fun y u => h _ (fun f l => u _ (m f l))⟩

theorem fst (p : Test H Γ P) (c : Y → U) : Test H (up Γ c) (fun z => P z.1) :=
  p.comp Prod.fst fun f l => .inr ⟨⟨f,l⟩,rfl⟩

theorem ex {p : X × Y → Prop} (q : Test H (up Γ c) p) (a : Gather V Γ) (r : SortCode H c) :
    Test H Γ (fun x => ∃ y, p (x,y)) := by
  obtain ⟨_,l⟩ := r.range
  refine ⟨q.read.ex l.2,fun b => ?_⟩
  let f := fun w : X × Old V => ∃ y, c y = w.2.val ∧ p (w.1,y)
  have d : BoundedDef.Def V (up Γ old) f := by
    refine BoundedDef.Def.ex (S := fun z : (X × Old V) × Y => c z.2 = z.1.2.val ∧ p (z.1.1,z.2)) ?_ l.2
    refine (BoundedDef.Def.eq (BoundedDef.Term.snd _ _) ((BoundedDef.Term.snd _ _).fst _)).and ?_
    apply q.read.comp (fun z : (X × Old V) × Y => (z.1.1,z.2))
    rintro _ (rfl|⟨j,rfl⟩)
    · exact BoundedDef.Term.snd _ _
    exact ((show BoundedDef.Term Γ j.val from .inl j.property).fst old).fst c
  obtain ⟨u,k⟩ := a b f d
  obtain ⟨z,mz⟩ := Image.double H.model b u
  obtain ⟨s,ms⟩ := PairLex.unionSet H.model z
  obtain ⟨t,dt,h⟩ := q.approx s
  have j := (Def.mem (Term.snd H Γ c) (Term.const H (.old u.property))).and dt
  refine ⟨_,j.ex l,fun x hx => ?_⟩
  have eq (y) (m : Mem V (c y) u.val) : t (x,y) ↔ p (x,y) := by
    apply h
    rintro _ (rfl|⟨i,rfl⟩)
    · exact (ms ⟨_,r.head y⟩).mpr ⟨_,(mz _).mpr (.inr rfl),m⟩
    exact (ms ⟨_,H.closed b.property (hx i.val i.property)⟩).mpr
      ⟨_,(mz _).mpr (.inl rfl),hx _ i.property⟩
  constructor
  · rintro ⟨y,m,t⟩
    exact ⟨y,(eq y m).mp t⟩
  rintro ⟨y,hy⟩
  obtain ⟨v,m,w,e,l⟩ := k x hx ⟨⟨_,r.head y⟩,y,rfl,hy⟩
  have h' : Mem V (c w) u.val := e.symm ▸ (show Mem V v.val u.val from m)
  exact ⟨w,h',(eq w h').mpr l⟩

theorem all {p : X × Y → Prop} (q : Test H (up Γ c) p) (a : Gather V Γ) (r : SortCode H c) :
    Test H Γ (fun x => ∀ y, p (x,y)) := (q.neg.ex a r).neg.congr fun _ => by simp

theorem window {P : Old V → Prop} (p : Test H {old} P) (b : Old V) : Window b P := by
  obtain ⟨_,d,h⟩ := p.approx b
  obtain ⟨s,l⟩ := R5WFreeze.Safe.slice d b
  exact ⟨s,fun x m => (l _ m).trans (h _ (by rintro _ rfl;exact m))⟩

theorem unary {P : Old V → Prop} (p : BoundedDef.Def V {old} P) (w : ∀ b, Window b P) :
    Test H {old} P := by
  refine ⟨p,fun b => ?_⟩
  obtain ⟨s,r⟩ := w b
  exact ⟨_,Def.mem (.inl rfl) (Term.const H (.old s.property)),fun x m => r x (m _ rfl)⟩
end Test

def Var (Γ : Set (X → U)) (x : X → U) := x ∈ Γ
theorem Var.term {x : X → U} (v : Var Γ x) (H : HeadData V) : Term H Γ x := .inl v
theorem Var.fst {x : X → U} (v : Var Γ x) (c : Y → U) : Var (up Γ c) (fun z => x z.1) :=
  .inr ⟨⟨x,v⟩,rfl⟩
theorem Var.snd (Γ : Set (X → U)) (c : Y → U) : Var (up Γ c) (fun z => c z.2) := .inl rfl

theorem lift₁ {p : Y → Prop} {x : X → Y} (d : Test H {c} p) (a : Var Γ (c ∘ x)) :
    Test H Γ (fun z => p (x z)) := d.comp x (by rintro _ rfl;exact a)

theorem lift₂ {p : Y × Z → Prop} {x : X → Y} {y : X → Z} {j : Z → U}
    (d : Test H (up {c} j) p) (a : Var Γ (c ∘ x)) (b : Var Γ (j ∘ y)) :
    Test H Γ (fun z => p (x z,y z)) := by
  apply d.comp (fun z => (x z,y z))
  rintro _ (rfl|⟨⟨i,l⟩,rfl⟩)
  · exact b
  obtain rfl : i = c := l
  exact a
end R5WArrivals
