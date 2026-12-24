import R5WArrivalsRule
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : E}

def TicketSet (H : HeadData V) (s : Old V) (a : O H) := Mem (part V) (obj H a) s

def Witness (P : Setup C H n K S) (g : U) (e : E) (β : Label H) (a : O H) :=
  ∃ s : Old V, TicketSet H s a ∧ ∀ b, TicketSet H s b → Permit P g e β (TicketSet H s) b

namespace Inputs
variable (q : Inputs M P e) (w : Test M.toHeadData {old} (P.base (view V g) e).member)
    (β : Label M.toHeadData)
include q w

theorem permit (t : Context M Γ) {s : X → Old V} {a : X → O M.toHeadData}
    (u : Var Γ (old ∘ s)) (r : Var Γ (mark ∘ a)) :
    Test M.toHeadData Γ (fun z => Permit P g e β (TicketSet M.toHeadData (s z)) (a z)) := by
  let H := M.toHeadData
  refine (Test.ofDef (Def.mem (Term.const H (.old (obj H (zero H)).property)) (r.term H))).and (t.exObj ?_)
  intro Y Δ t₁ π m h l
  refine (Test.ofDef (R5WFreeze.Safe.issued_def (a := a ∘ π) (g := h) ((m.var r).term H) (l.term H))).and ?_
  refine (Test.ofDef (R5WFreeze.Safe.on_def H (x := h) (y := fun _ => NatPlus.wObj H) (l.term H)
    (Term.const H (.old H.shared)))).and (t₁.allNum ?_)
  intro Z Θ t₂ ρ k i d
  refine t₂.allObj ?_
  intro W Λ t₃ σ j x c
  let f := m.trans (k.trans j)
  refine (Test.ofDef (R5WFreeze.Safe.at_def H (g := h ∘ ρ ∘ σ) (j := i ∘ σ) (r := x)
    (((k.trans j).var l).term H) ((j.var d).term H) (c.term H))).imp ?_
  refine Test.and (t₃.allNum ?_) ((q.hit w t₃ c).and ((lift₁ (x := x) (q.fixed β) c).or (t₃.exOrd ?_)))
  · intro A Φ t₄ τ p v p₁
    refine t₄.allOrd ?_
    intro B Ξ _ υ o b p₂
    refine (Test.ofDef ?_).imp (Test.ofDef (Def.mem (p₂.term H) ((((f.trans p).trans o).var r).term H)))
    apply q.slot.comp (fun z : B => ((x (τ (υ z)),v (υ z)),b z))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨i,h⟩,rfl⟩⟩,rfl⟩)
    · exact p₂.term H
    · exact (o.var p₁).term H
    obtain rfl : i = old := h
    exact ((p.trans o).var c).term H
  intro A Φ _ τ p b p₁
  exact (Test.ofDef (Def.mem (p₁.term H) (((f.trans p).var r).term H))).and
    ((lift₂ (x := x ∘ τ) (y := b) q.named (p.var c) p₁).and
      (Test.ofDef (Def.mem (p₁.term H) (((f.trans p).var u).term H))))

theorem witness : Test M.toHeadData {mark} (Witness P g e β) := by
  let H := M.toHeadData
  refine (ctx P.names (ords H)).exObj ?_
  intro X Γ t π m s r
  refine (Test.ofDef (Def.mem ((m.var (show Var {mark} (mark (H := H)) from rfl)).term H)
    (r.term H))).and (t.allOrd ?_)
  intro Y Δ v ρ k b f
  exact (Test.ofDef (Def.mem (f.term H) ((k.var r).term H))).imp
    (q.permit w β v (s := s ∘ ρ) (a := b) (k.var r) f)
end Inputs

theorem prefixSet {R : O H → Prop} (q : Test H {mark} R) (a : O H) :
    ∃ s, ∀ b, TicketSet H s b ↔ b < a ∧ R b := by
  obtain ⟨p,d,h⟩ := q.approx (obj H a)
  have e : Def H {old} (fun x : Old V => ∃ b, obj H b = x ∧ b < a ∧ p b) := by
    refine R5WFreeze.Safe.exOrd ?_
    intro Y Δ π m b l
    exact (R5WFreeze.Safe.eq_old_def (x := obj H ∘ b) (y := π) l (m.term (.inl rfl))).and
      ((Def.mem l (Term.const H (.old (obj H a).property))).and (d.comp b (by rintro _ rfl;exact l)))
  obtain ⟨s,m⟩ := R5WFreeze.Safe.slice e (obj H a)
  have sep : Bare.Endpoint.Inside.Def (part V) {id} (fun x => Mem (part V) x s) :=
    Bare.Endpoint.Inside.Def.mem (.inl rfl) (.const s)
  obtain ⟨u,k⟩ := sep.separate H.model (obj H a)
  refine ⟨u,fun b => ?_⟩
  refine (k (obj H b)).trans (and_congr_right fun l => (m _ l).trans ?_)
  constructor
  · rintro ⟨c,t,_,r⟩
    obtain rfl := obj_inj H t
    exact (h _ (by rintro _ rfl;exact l)).mp r
  intro v
  exact ⟨b,rfl,l,(h _ (by rintro _ rfl;exact l)).mpr v⟩

variable {β : Label M.toHeadData}

theorem flag_iff (step : ∀ a, P.kept (view V g) a e ↔ Permit P g e β (fun b => P.kept (view V g) b e) a)
    (q : Test M.toHeadData {mark} (Witness P g e β)) (a : O M.toHeadData) :
    P.kept (view V g) a e ↔ Witness P g e β a := by
  let H := M.toHeadData
  have d : BoundedDef.Def V {mark} (fun b => P.kept (view V g) b e) :=
    P.kept_def (known_view (.const g)) (e := fun _ => e) (a := id) (.const _) (.inl rfl)
  have s := ((d.iff q.read).neg)
  by_contra no
  obtain ⟨b,h,m⟩ := HullTriangle.least_ord s ⟨a,no⟩
  apply h
  have ih (c) (l : c < b) : P.kept (view V g) c e ↔ Witness P g e β c :=
    not_not.mp (m c l)
  constructor
  · intro k
    obtain ⟨u,v⟩ := prefixSet q b
    obtain ⟨w,j⟩ := NameCode.adjoin H u (obj H b)
    refine ⟨w,(j _).mpr (.inr rfl),fun c l => ?_⟩
    have good : c ≤ b ∧ P.kept (view V g) c e := by
      rcases (j _).mp l with t|t
      · obtain ⟨lt,r⟩ := (v c).mp t
        exact ⟨lt.le,(ih c lt).mpr r⟩
      obtain rfl := obj_inj H t
      exact ⟨le_rfl,k⟩
    apply ((step _).mp good.2).mono
    intro i r t
    have lt := r.trans_le good.1
    exact (j _).mpr (.inl ((v i).mpr ⟨lt,(ih _ lt).mp t⟩))
  rintro ⟨w,l,p⟩
  exact (step _).mpr ((p _ l).mono fun i lt t => (ih i lt).mpr ⟨w,t,p⟩)

theorem picked (run : P.run g) (clock : Stamped C) (f : P.Frozen (view V g))
    (q : Inputs M P e) (w : Test M.toHeadData {old} (P.base (view V g) e).member) :
    Test M.toHeadData {old} (P.picked (view V g) e) := by
  let H := M.toHeadData
  obtain ⟨b,h⟩ := selects run e
  have r := recurrence run clock f h
  have cert := q.witness w b
  have flags := cert.congr fun a => (flag_iff r cert a).symm
  have t := ctx P.names (objects H)
  have x : Var {old} (old (V := V)) := rfl
  refine Test.congr (Q := P.picked (view V g) e) (P := fun z => P.hit (P.base (view V g) e)
    ((P.raw e).name z) z ∧ ((P.raw e).name z = b ∨ ∃ a : O H, (P.raw e).name z = ↑a ∧
    P.kept (view V g) a e)) ?_ fun z => (h z).symm
  refine (q.hit w t (x := id) x).and ((q.fixed b).or (t.exOrd ?_))
  intro Y Δ _ π m a l
  exact (lift₂ (x := π) (y := a) q.named (m.var x) l).and (lift₁ (x := a) flags l)
end R5WArrivals
