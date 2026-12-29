import R5HighFuseReflect
import OneYTruth.Gap.OldLogic

/-! 含参数的纯成员公式。通用旧图证书只需要不受限量词和分离。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function Formula EdgeCode
open BoundedDef HeadClock
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ}
  {P Q : X → Prop} {f g u : X → U}

def PureDef (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ p : Formula, Matrix false p ∧ ∃ e : ℕ → X → U, (∀ i, Term Γ (e i)) ∧
    ∀ x, Sat V p (fun i => e i x) ↔ P x

namespace PureDef
theorem congr (p : PureDef V Γ P) (e : ∀ x, P x ↔ Q x) : PureDef V Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem comp (p : PureDef V Γ P) (l : Y → X) (incl : ∀ t ∈ Γ, Term Δ (t ∘ l)) :
    PureDef V Δ (P ∘ l) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q,m,fun i => e i ∘ l,fun i => (d i).comp l incl,fun y => t _⟩

theorem fst (p : PureDef V Γ P) (c : Y → U) : PureDef V (up Γ c) (fun z => P z.1) :=
  p.comp Prod.fst (fun f h => (show Term Γ f from .inl h).fst c)

theorem neg (p : PureDef V Γ P) : PureDef V Γ (fun x => ¬P x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun x => not_congr (t x)⟩

theorem and (p : PureDef V Γ P) (q : PureDef V Γ Q) : PureDef V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',_,s⟩ := OldDef.renameOld m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := OldDef.renameOld n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  let pair := fun i => if i%2 = 0 then e (i/2) else l (i/2)
  refine ⟨p'.and q',.both m' n',pair,?_,fun x =>
    and_congr ((s (V:=V) _).trans ?_) ((u (V:=V) _).trans ?_)⟩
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

theorem or (p : PureDef V Γ P) (q : PureDef V Γ Q) : PureDef V Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem imp (p : PureDef V Γ P) (q : PureDef V Γ Q) : PureDef V Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : PureDef V Γ P) (q : PureDef V Γ Q) : PureDef V Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem eq (l : Term Γ f) (r : Term Γ g) : PureDef V Γ (fun x => f x = g x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real]

theorem mem (l : Term Γ f) (r : Term Γ g) : PureDef V Γ (fun x => Mem V (f x) (g x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem pair (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    PureDef V Γ (fun x => Graph.Pair V (f x) (g x) (u x)) := by
  refine ⟨_,Val.pair_matrix 0 1 2,fun i => if i = 0 then f else if i = 1 then g else u,?_,?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  exact fun _ => Graph.pair_real 0 1 2

theorem existsOne (a : U) {R : X → U → Prop}
    (p : PureDef V (up Γ id) (fun z => R z.1 z.2)) : PureDef V Γ (fun x => ∃ y, R x y) := by
  classical
  obtain ⟨φ,m,e,d,t⟩ := p
  choose g h using fun i => (d i).split a
  let use := fun i => e i = (fun z => z.2)
  let slot := fun i => if use i then 0 else i+1
  have ok (i) : Term Γ (g i) := (h i).elim And.left And.left
  obtain ⟨q,n,_,w⟩ := OldDef.renameOld m slot (width φ+2) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let v := fun i => g (i-1)
  refine ⟨.ex 0 q,.exists' _ rfl n,v,fun _ => ok _,?_⟩
  intro x
  let σ := fun i => v i x
  refine exists_congr fun y => (w (V := V) _).trans (Iff.trans ?_ (t (x,y)))
  have eq : update σ 0 y ∘ slot = fun i => e i (x,y) := by
    funext i
    simp only [comp_apply,slot]
    split
    · next p => exact (update_self _ _ _).trans (congrFun p (x,y)).symm
    next p =>
      rw [update_of_ne (by omega)]
      have a := ((h i).resolve_right fun b => p b.2).2
      simp [σ,v,a]
  rw [eq]

theorem ex (a : U) {R : X → U → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → U, Term Δ y → PureDef V Δ (fun z => R (π z) (y z))) :
    PureDef V Γ (fun x => ∃ y, R x y) :=
  existsOne a (h _ (BoundedDef.Map.fst Γ id) _ (Term.snd _ _))

theorem all (a : U) {R : X → U → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ y : Y → U, Term Δ y → PureDef V Δ (fun z => R (π z) (y z))) :
    PureDef V Γ (fun x => ∀ y, R x y) :=
  (ex (R := fun x y => ¬ R x y) a fun π w y u => (h π w y u).neg).neg.congr fun _ => by simp

theorem unary {p : Formula} (m : Matrix false p) (σ : ℕ → X → U)
    (h : ∀ i, Term {f} (σ i)) (a : U) :
    ∃ q, Matrix false q ∧ ¬q.free false 2 ∧ ∃ env : ℕ → U, env 1 = a ∧
      ∀ x, Sat V q (update env 0 (f x)) ↔ Sat V p (fun i => σ i x) := by
  classical
  have pick (i) : ∃ u, σ i = f ∨ ∀ x, σ i x = u := by
    rcases h i with e|⟨b,t⟩
    · exact ⟨a,.inl e⟩
    exact ⟨b,.inr t⟩
  choose d e using pick
  let w := fun i => if σ i = f then 0 else i+3
  let env := fun i => if i = 1 then a else d (i-3)
  obtain ⟨q,n,l,t⟩ := OldDef.renameOld m w (width p+4) (by
    intro i v
    have := BoundedDef.free_lt v
    unfold w; split <;> omega)
  refine ⟨q,n,?_,env,by simp [env],fun x => (t _).trans ?_⟩
  · intro b
    obtain ⟨i,_,s⟩ := l _ b
    unfold w at s; split at s <;> omega
  apply Iff.of_eq
  apply congrArg (Sat V p)
  funext i
  simp only [comp_apply,w]
  split
  · next h => simp [h]
  next h =>
    rw [update_of_ne (by omega)]
    simp (disch := omega) only [env,if_neg,Nat.add_sub_cancel]
    exact ((e i).resolve_left h x).symm

theorem finite {I : Type} [Fintype I] {p : I → X → Prop} (a : U) (h : ∀ i, PureDef V Γ (p i)) :
    PureDef V Γ (fun x => ∀ i, p i x) := by
  classical
  have pick (s : Finset I) : PureDef V Γ (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty => exact (eq (Term.const a) (Term.const a)).congr fun _ => by simp
    | @insert i s _ ih => exact ((h i).and ih).congr fun _ => by simp
  simpa only [Finset.mem_univ,forall_const] using pick Finset.univ

theorem any {I : Type} [Fintype I] {p : I → X → Prop} (a : U) (h : ∀ i, PureDef V Γ (p i)) :
    PureDef V Γ (fun x => ∃ i, p i x) :=
  (finite a fun i => (h i).neg).neg.congr fun _ => by simp

theorem trace {P : Old V → Prop} (H : HeadData V) (p : PureDef (part V) {id} P) (a : Old V) :
    Trace a P := by
  obtain ⟨φ,m,σ,h,t⟩ := p
  obtain ⟨q,n,f₀,env,w,e⟩ := unary (V := part V) m σ h a
  obtain ⟨y,k⟩ := H.model.separate q n f₀ env (fun _ _ => False)
  rw [w] at k
  exact ⟨y,fun x => (k _).trans (and_congr Iff.rfl ((e x).trans (t x)))⟩

include H in
theorem outer {G : Set (X → Old V)} {L : Set (X → U)} (p : PureDef (part V) G P)
    (h : ∀ t ∈ G, Term L (fun x => (t x).val)) : Def V L P := by
  obtain ⟨φ,m,e,d,b⟩ := p
  refine (Def.head H m e ?_).congr b
  intro i
  rcases d i with q|⟨v,t⟩
  · exact h _ q
  exact .inr ⟨v.val,fun x => congrArg Subtype.val (t x)⟩

end PureDef
end R5HighFuse
