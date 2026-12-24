import R5WRegister

/-! Independence of the first table from the yet unpriced clock. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WLogic
noncomputable section

def single (H : HeadData V) : Events V Unit where
  code _ := (num H 0).val
  bound := (num H 1).val
  cover u := by
    refine ((bump_exists H (num H 0)).choose_spec u).trans ?_
    exact ⟨fun t => ⟨(),(t.resolve_left ((PacketTower.zero H).choose_spec.2 u)).symm⟩,
      fun ⟨_,e⟩ => .inr e.symm⟩
  order := (Def.eq (Term.const H.height) (Term.const H.height)).congr fun _ =>
    ⟨fun _ => le_of_eq (Subsingleton.elim _ _),fun _ => rfl⟩

def singleChart (H : HeadData V) (n : ℕ) : Chart (single H) H n where
  site _ := toLex (0,toLex (toLex (fun _ => zero H),false))
  strict := by intro x y h; exact (h.ne (Subsingleton.elim _ _)).elim
  row j := by
    have t := Def.eq (V := V) (Γ := {(single H).code}) (Term.const H.height) (Term.const H.height)
    by_cases a : (0 : Fin 5) = j
    · exact t.congr fun _ => ⟨fun _ => a, fun _ => rfl⟩
    exact t.neg.congr fun _ => ⟨fun q => (q rfl).elim,fun q => (a q).elim⟩
  digits _ := Eval.constAxis _

namespace Setup
variable (P : Setup C H n K S) {g : U}

theorem base_first (W : Bits V) : P.base W P.first = P.raw P.first := by
  dsimp only [base]
  generalize P.raw P.first = t
  cases t
  congr 1
  funext x
  exact propext ⟨fun m => m.1 rfl,fun b => ⟨fun _ => b,fun u h => ((P.bottom u).not_gt h).elim⟩⟩

theorem first_picked (v : P.run g) (x : Old V) :
    P.picked (view V g) P.first x ↔ P.hit (P.raw P.first) ↑(zero H) x ∨
      ∃ a, P.kept (view V g) a P.first ∧ P.hit (P.raw P.first) ↑a x := by
  unfold picked
  rw [P.prep_eq v,initial,P.base_first]
  refine or_congr_left' fun _ => ⟨fun ⟨t,z,_⟩ => z rfl ▸ t,fun t => ?_⟩
  have h := (P.hit_bad_name t).1
  exact ⟨h.symm ▸ t,fun _ => h,fun b => (b rfl).elim⟩

theorem first_small (g : U) : Def V {mark} (fun a => P.kept (view V g) a P.first) := by
  apply (P.flags g).comp (fun a => (P.first,a))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact .inl rfl
  obtain rfl : j = C.code := hj
  exact Term.const (C.code P.first)

variable {F : Type} [LinearOrder F] {B : Events V F} (Q : Setup B H n K S) {h : U}

theorem hit_eq (prio : P.p = Q.p) (ar : P.A = Q.A) : P.hit = Q.hit := by
  funext T a x
  unfold hit Occurs greedy BelowBad Table.bad Table.candidate
  have botEq (R : Raw (Tests V)) (b : letI := numOrder H; KeyDecode.Numbers R) :
      letI := numOrder H; letI := numBot (H := H) b; (⊥ : Num V) = R.zero := rfl
  simp only [P.adm,Q.adm,prio,botEq P.A P.h,botEq Q.A Q.h,ar]

theorem sameBottom (v : P.run g) (w : Q.run h) (prio : P.p = Q.p) (ar : P.A = Q.A)
    (slots : P.slots = Q.slots) (raw : P.raw P.first = Q.raw Q.first) :
    (∀ a, P.kept (view V g) a P.first ↔ Q.kept (view V h) a Q.first) ∧
    P.picked (view V g) P.first = Q.picked (view V h) Q.first ∧
    P.actual (view V g) P.first = Q.actual (view V h) Q.first := by
  have eq := P.hit_eq Q prio ar
  let R := fun a => P.kept (view V g) a P.first ↔ Q.kept (view V h) a Q.first
  have ok (a) (m : ∀ b, b < a → R b) (x : Old V) (l : (Q.raw Q.first).name x < ↑a) :
      P.picked (view V g) P.first x ↔ Q.picked (view V h) Q.first x := by
    rw [P.first_picked v,Q.first_picked w,raw,eq]
    refine or_congr_right' fun _ => (exists_congr fun b => and_congr_left fun t => m b ?_)
    rw [(Q.hit_bad_name t).1] at l
    exact WithBot.coe_lt_coe.mp l
  have all : ∀ a, R a := by
    intro j
    by_contra n
    obtain ⟨a,ne,min⟩ := least_ord (((P.first_small g).iff (Q.first_small h)).neg) ⟨j,n⟩
    apply ne
    rw [P.request v,Q.request w]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact ⟨fun _ u l => ((Q.bottom u).not_gt l).elim,fun _ u l => ((P.bottom u).not_gt l).elim⟩
    refine exists_congr fun y => exists_congr fun d => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun i => ?_
    unfold mother
    rw [raw,slots]
    exact and_congr_left fun l => ok a (fun b t => not_not.mp (min b t)) _ l.1
  refine ⟨all,?_,?_⟩
  · funext x
    apply propext
    rw [P.first_picked v,Q.first_picked w,raw,eq]
    exact or_congr Iff.rfl (exists_congr fun a => and_congr_left' (all a))
  dsimp only [actual]
  rw [P.base_first,Q.base_first,raw]
  congr 1
  funext x
  apply propext
  simp only [true_implies]
  exact and_congr_right fun _ => or_congr Iff.rfl (exists_congr fun a => and_congr_left' (all a))
end Setup
end
end R5WRegister
