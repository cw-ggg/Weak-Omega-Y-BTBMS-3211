import R5WEarlyClub

/-! 读入上一行的局部旧码，允许对旧部任意量化。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R5WArrivals R5WRegister R5WLogic R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  {W : X → Old V → Prop} {P Q : X → Prop} {c : Y → U}

def Reads (b s : Old V) (q : Old V → Prop) := ∀ y, Mem (part V) y b → (Mem (part V) y s ↔ q y)

structure Stage (H : HeadData V) (Γ : Set (X → U)) (W : X → Old V → Prop) (P : X → Prop) : Prop where
  read : BoundedDef.Def V Γ P
  approx : Often H (fun b => ∃ d : X × Old V → Prop, Def H (up Γ old) d ∧
    ∀ x, Box Γ b x → ∀ s, Reads b s (W x) → (d (x,s) ↔ P x))

namespace Stage

theorem ofTest (p : Test H Γ P) : Stage H Γ W P := by
  refine ⟨p.read,Often.always ?_⟩
  intro b
  obtain ⟨_,d,h⟩ := p.approx b
  exact ⟨_,d.fst old,fun x m _ _ => h x m⟩

theorem ofDef (p : Def H Γ P) : Stage H Γ W P := ofTest (.ofDef p)

theorem congr (p : Stage H Γ W P) (h : ∀ x, P x ↔ Q x) : Stage H Γ W Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ p

theorem neg (p : Stage H Γ W P) : Stage H Γ W (fun x => ¬P x) := by
  refine ⟨p.read.neg,p.approx.mono ?_⟩
  rintro b _ ⟨d,l,h⟩
  exact ⟨_,l.neg,fun x m s r => not_congr (h x m s r)⟩

theorem and (p : Stage H Γ W P) (q : Stage H Γ W Q) : Stage H Γ W (fun x => P x ∧ Q x) := by
  refine ⟨p.read.and q.read,(p.approx.and q.approx).mono ?_⟩
  rintro b _ ⟨⟨_,l,h⟩,_,d,k⟩
  exact ⟨_,l.and d,fun x m s r => and_congr (h x m s r) (k x m s r)⟩

theorem imp (p : Stage H Γ W P) (q : Stage H Γ W Q) : Stage H Γ W (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem or (p : Stage H Γ W P) (q : Stage H Γ W Q) : Stage H Γ W (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem comp (p : Stage H Γ W P) (π : Y → X) (m : Ren Δ Γ π) : Stage H Δ (W ∘ π) (P ∘ π) := by
  refine ⟨p.read.comp π (fun f h => .inl (m f h)),p.approx.mono ?_⟩
  rintro b _ ⟨d,l,h⟩
  refine ⟨fun z => d (π z.1,z.2),?_,fun x v => h _ (fun f i => v _ (m f i))⟩
  apply l.comp (fun z : Y × Old V => (π z.1,z.2))
  rintro _ (rfl|⟨j,rfl⟩)
  · exact Term.snd _ _ _
  exact (show Term H Δ (j.val ∘ π) from .inl (m _ j.property)).fst old

theorem ex (a : Frame H Γ) (r : SortCode H c) {p : X × Y → Prop}
    (q : Stage H (up Γ c) (W ∘ Prod.fst) p) : Stage H Γ W (fun x => ∃ y, p (x,y)) := by
  obtain ⟨_,e⟩ := r.range
  refine ⟨q.read.ex e.2,(q.approx.and (a.reflect r q.read)).mono ?_⟩
  rintro b _ ⟨⟨d,l,h⟩,k⟩
  have t : Def H (up (up Γ old) c) (fun z => d ((z.1.1,z.2),z.1.2)) := by
    apply l.comp (fun z : (X × Old V) × Y => ((z.1.1,z.2),z.1.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
    · exact (Term.snd H _ _).fst _
    · exact Term.snd H _ _
    exact ((show Term H Γ j.val from .inl j.property).fst old).fst c
  refine ⟨_,((Def.mem (Term.snd H _ _) (.const _ (.old b.property))).and t).ex e,?_⟩
  intro x m s w
  have eq (y) (u : Mem V (c y) b.val) : d ((x,y),s) ↔ p (x,y) := by
    refine h _ ?_ s w
    rintro _ (rfl|⟨j,rfl⟩)
    · exact u
    exact m _ j.property
  constructor
  · rintro ⟨y,u,f⟩
    exact ⟨y,(eq _ u).mp f⟩
  intro v
  obtain ⟨y,u,f⟩ := k x m v
  exact ⟨_,u,(eq _ u).mpr f⟩

theorem all (a : Frame H Γ) (r : SortCode H c) {p : X × Y → Prop}
    (q : Stage H (up Γ c) (W ∘ Prod.fst) p) : Stage H Γ W (fun x => ∀ y, p (x,y)) :=
  (q.neg.ex a r).neg.congr fun _ => by simp
end Stage
theorem Frame.allObj (t : Frame H Γ) {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∀ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t (objects _)

theorem Frame.exObj (t : Frame H Γ) {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∃ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t (objects _)

theorem Frame.allNum (t : Frame H Γ) {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∀ y, p z y) :=
  (h (t.extend (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t (nums _)

theorem Frame.exNum (t : Frame H Γ) {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∃ y, p z y) :=
  (h (t.extend (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t (nums _)

theorem Frame.allOrd (t : Frame H Γ) {p : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → O H, Var Δ (mark ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∀ y, p z y) :=
  (h (t.extend (ords _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).all t (ords _)

theorem Frame.exOrd (t : Frame H Γ) {p : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Frame H Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → O H, Var Δ (mark ∘ y) → Stage H Δ (W ∘ π) (fun z => p (π z) (y z))) :
    Stage H Γ W (fun z => ∃ y, p z y) :=
  (h (t.extend (ords _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t (ords _)

end R5WEarly
