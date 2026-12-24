import R5WFreezeRows
import OneYTruth.Gap.OldLogic

/-! Pure head formulas with parameters, adapting BoundedDef to unbounded old quantifiers. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO OneY.PairPTO.ACA Second Function Formula
open BoundedDef EdgeCode HeadClock R5WDescent R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {Δ : Set (Y → Old V)} {P Q : X → Prop}
  {f g u : X → Old V} {c : Y → Old V}

def Form (V : ℕ → U → U → Prop) (Γ : Set (X → Old V)) (P : X → Prop) :=
  ∃ p, Matrix false p ∧ ∃ e : ℕ → X → Old V, (∀ i, Term Γ (e i)) ∧
    ∀ x, Sat (part V) p (fun i => e i x) ↔ P x

namespace Form

theorem congr (p : Form V Γ P) (e : ∀ x, P x ↔ Q x) : Form V Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem comp (p : Form V Γ P) (l : Y → X) (incl : ∀ t ∈ Γ, Term Δ (t ∘ l)) :
    Form V Δ (P ∘ l) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q,m,fun i => e i ∘ l,fun i => (d i).comp l incl,fun y => t _⟩

theorem fst (p : Form V Γ P) (c : Y → Old V) : Form V (up Γ c) (fun z => P z.1) :=
  p.comp Prod.fst (fun f h => (show Term Γ f from .inl h).fst c)

theorem neg (p : Form V Γ P) : Form V Γ (fun x => ¬P x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun x => not_congr (t x)⟩

theorem and (p : Form V Γ P) (q : Form V Γ Q) : Form V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',_,s⟩ := OldDef.renameOld m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := OldDef.renameOld n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  let pair := fun i => if i%2 = 0 then e (i/2) else l (i/2)
  refine ⟨p'.and q',.both m' n',pair,?_,fun x =>
    and_congr ((s _).trans ?_) ((u _).trans ?_)⟩
  · intro i
    unfold pair
    split
    · exact d _
    exact j _
  · convert t x using 1
    apply Iff.of_eq
    congr 1
    funext i
    simp (disch := omega) only [comp_apply,pair,if_pos,show 2*i/2 = i by omega]
  · convert v x using 1
    apply Iff.of_eq
    congr 1
    funext i
    simp (disch := omega) only [comp_apply,pair,if_neg,show (2*i+1)/2 = i by omega]

theorem or (p : Form V Γ P) (q : Form V Γ Q) : Form V Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem imp (p : Form V Γ P) (q : Form V Γ Q) : Form V Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : Form V Γ P) (q : Form V Γ Q) : Form V Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem eq (l : Term Γ f) (r : Term Γ g) : Form V Γ (fun x => f x = g x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real]

theorem mem (l : Term Γ f) (r : Term Γ g) : Form V Γ (fun x => Mem (part V) (f x) (g x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem pair (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    Form V Γ (fun t => Graph.Pair (part V) (f t) (g t) (u t)) := by
  refine ⟨Graph.pair 0 1 2,Pure.pair_matrix ..,fun i => if i = 0 then f else if i = 1 then g else u,
    ?_,fun _ => ?_⟩
  · intro i;dsimp only;split_ifs <;> assumption
  simp [Sat,Graph.pair_real]

theorem entry (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    Form V Γ (fun t => Graph.Entry (part V) (f t) (g t) (u t)) := by
  refine ⟨Graph.entry 0 1 2,Pure.entry_matrix ..,fun i => if i = 0 then f else if i = 1 then g else u,
    ?_,fun _ => ?_⟩
  · intro i;dsimp only;split_ifs <;> assumption
  simp [Sat,Graph.entry_real]

theorem ex (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → Old V)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ f : Y → Old V, Term Δ f → Form V Δ (fun y => P (π y) (f y))) :
    Form V Γ (fun v => ∃ f, P v f) := by
  classical
  obtain ⟨φ,m,e,d,u⟩ := h Prod.fst (BoundedDef.Map.fst Γ id) Prod.snd (Term.snd _ _)
  choose g w using fun i => (d i).split (NatPlus.wObj H)
  let use := fun i => e i = Prod.snd
  let slot := fun i => if use i then 0 else i+1
  obtain ⟨q,n,_,t⟩ := OldDef.renameOld m slot (width φ+2) (by
    intro i l;have := BoundedDef.free_lt l;unfold slot;split <;> omega)
  let v := fun i => g (i-1)
  refine ⟨.ex 0 q,.exists' _ rfl n,v,fun i => (w _).elim And.left And.left,fun x => ?_⟩
  refine exists_congr fun y => (t _).trans ?_
  have eq : update (fun i => v i x) 0 y ∘ slot = fun i => e i (x,y) := by
    funext i
    simp only [comp_apply,slot]
    split
    · next p => exact (update_self _ _ _).trans (congrFun p (x,y)).symm
    next p =>
      have a := ((w i).resolve_right fun b => p b.2).2
      simp [v,a]
  rw [eq]; exact u _

theorem all (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → Old V)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ f : Y → Old V, Term Δ f → Form V Δ (fun y => P (π y) (f y))) :
    Form V Γ (fun v => ∀ f, P v f) :=
  (ex H (P := fun v f => ¬ P v f) (fun π m f t => (h π m f t).neg)).neg.congr fun _ => not_exists_not

theorem low (H : HeadData V) (p : Form V Γ P) {Ω : Set (X → U)}
    (h : ∀ f ∈ Γ, Term Ω (old ∘ f)) : Def V Ω P := by
  obtain ⟨q,m,e,d,t⟩ := p
  refine (Def.head H m e ?_).congr t
  intro i
  rcases d i with b|⟨u,b⟩
  · exact h _ b
  exact .inr ⟨u.val,fun x => congrArg Subtype.val (b x)⟩
end Form
end
end R5WTerminal
