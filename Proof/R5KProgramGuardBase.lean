import R5KProgramCompiler
import Carry.BareBack

/-! A finite check of all order laws up to the proposed code.  It is redundant on
standard inputs. Internally it gives strict totality without transferring any
standard-only correctness statement to nonstandard numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5KProgram.Finite
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Nat.Partrec (Code)
open scoped Classical

private theorem builtWitness {c : Code} (hc : NoSearch c) : ∃ f, Built f c := by
  induction c with
  | zero => exact ⟨_,.zero⟩
  | succ => exact ⟨_,.succ⟩
  | left => exact ⟨_,.left⟩
  | right => exact ⟨_,.right⟩
  | pair _ _ x y => exact (x hc.1).elim fun _ a => (y hc.2).elim fun _ b => ⟨_,.pair a b⟩
  | comp _ _ x y => exact (x hc.1).elim fun _ a => (y hc.2).elim fun _ b => ⟨_,.comp a b⟩
  | prec _ _ x y => exact (x hc.1).elim fun _ a => (y hc.2).elim fun _ b => ⟨_,.prec a b⟩
  | rfind' => exact False.elim hc

/-- One compiler witness works in every raw arithmetic model. -/
theorem uniformTest {P : Raw.Pred} {r : Nat → Nat → Prop} (hp : Raw.PRPred P)
    (std : ∀ x y, P RawModel.standardModel (Nat.pair x y) ↔ r x y) :
    ∃ T : BitTest r, ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x y : N), W (indexOf T.program) x y ↔ P R (R.pair x y) := by
  obtain ⟨c,hc,h⟩ := hp
  obtain ⟨f,b⟩ := builtWitness (Raw.bit_noSearch hc)
  have eq {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x y : N) : W (indexOf (Raw.bit c)) x y ↔ P R (R.pair x y) := by
    rw [R.test]; exact (R.bit_iff c hc _).trans (h R _)
  have fe : f = fun n : Nat => if r n.unpair.1 n.unpair.2 then 1 else 0 := by
    funext n
    obtain ⟨x,y,rfl⟩ : ∃ x y, Nat.pair x y = n := ⟨_,_,Nat.pair_unpair n⟩
    rw [Nat.unpair_pair]
    let S := RawModel.standardModel
    have e := S.test (Raw.bit c) x y
    rw [eq S] at e
    have ok := (std x y).symm.trans e
    apply Part.some_injective
    rw [← b.eval]
    apply Part.eq_some_iff.mpr
    split
    · next v => exact ok.mp v
    · next v => exact (S.bit_output c hc (S.pair x y)).resolve_right (mt ok.mpr v)
  rw [fe] at b
  exact ⟨⟨_,b⟩,fun R => eq R⟩

structure Source (D : Nat → Prop) (E : Nat → Nat → Prop) where
  membership : BitTest (fun i _ => D i)
  comparison : BitTest E

variable {N : Type} {W : Nat → N → N → Prop} {D : Nat → Prop} {E : Nat → Nat → Prop}

def Source.dom (s : Source D E) := some (indexOf s.membership.program)
def Source.rel (s : Source D E) := indexOf s.comparison.program


def Laws (r : N → N → Prop) (x y z : N) : Prop :=
  ¬r x x ∧ (r x y → r y z → r x z) ∧ (¬r x y → ¬r y x → x = y)

def Checks [LinearOrder N] (c : Source D E) (W : Nat → N → N → Prop) (i : N) : Prop :=
  Descent.inside W c.dom i ∧ ∀ x ≤ i, ∀ y ≤ i, ∀ z ≤ i,
    Descent.inside W c.dom x → Descent.inside W c.dom y → Descent.inside W c.dom z →
      Laws (W c.rel) x y z

theorem pr_rel (a : Code) (h : NoSearch a) {f g : Raw.Func} (hf : Raw.PR f) (hg : Raw.PR g) :
    Raw.PRPred (fun {_N} _ _ {W} R x => W (indexOf a) (f R x) (g R x)) := by
  obtain ⟨b,hb,t⟩ := hf.pair hg
  refine ⟨.comp a b,⟨h,hb⟩,?_⟩
  intro N _ _ W R x
  exact (R.comp_eval (t R x)).trans (R.test a _ _).symm

private theorem checked (c : Source D E) : Raw.PRPred
    (fun {_N} _ _ {W} R a => Checks c W (R.left a)) := by
  have d := c.membership.bounded
  have e := c.comparison.bounded
  have dx := pr_rel _ d Raw.PR.id.left.left.right Raw.PR.id.left.left.right
  have dy := pr_rel _ d Raw.PR.id.left.right Raw.PR.id.left.right
  have dz := pr_rel _ d Raw.PR.id.right Raw.PR.id.right
  have xx := pr_rel _ e Raw.PR.id.left.left.right Raw.PR.id.left.left.right
  have xy := pr_rel _ e Raw.PR.id.left.left.right Raw.PR.id.left.right
  have yx := pr_rel _ e Raw.PR.id.left.right Raw.PR.id.left.left.right
  have yz := pr_rel _ e Raw.PR.id.left.right Raw.PR.id.right
  have xz := pr_rel _ e Raw.PR.id.left.left.right Raw.PR.id.right
  have same := Raw.PR.id.left.left.right.eq Raw.PR.id.left.right
  have laws := xx.neg.and ((xy.imp (yz.imp xz)).and (xy.neg.imp (yx.neg.imp same)))
  have checkZ := (dx.imp (dy.imp (dz.imp laws))).allBound Raw.PR.id.left.left.left.succ
  have checkY := checkZ.allBound Raw.PR.id.left.left.succ
  have checkX := checkY.allBound Raw.PR.id.left.succ
  refine ((pr_rel _ d Raw.PR.id.left Raw.PR.id.left).and checkX).of_iff ?_
  intro N _ _ W R a
  simp only [Checks, Laws, Descent.inside, Source.dom, Source.rel, R.s,
    R.M.lt_next_iff, R.left_pair, R.right_pair]

private theorem standard_checks (c : Source D E)
    (line : IsStrictTotalOrder {x // D x} (fun a b => E a.val b.val)) (i : Nat) :
    Checks c standard i ↔ D i := by
  simp only [Checks, Laws, Descent.inside, Source.dom, Source.rel, c.membership.std, c.comparison.std]
  refine and_iff_left fun x _ y _ z _ hx hy hz => ?_
  let a := (⟨x,hx⟩ : Subtype D)
  let b := (⟨y,hy⟩ : Subtype D)
  let d := (⟨z,hz⟩ : Subtype D)
  exact ⟨line.irrefl a, line.trans a b d, fun h g => congrArg Subtype.val (line.trichotomous a b h g)⟩

/-- All quantifiers, including the bound, use the numbers of the model. -/
structure Checked (c : Source D E) where
  test : BitTest (fun i _ => D i)
  spec : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (_R : RawModel W) (i j : N), W (indexOf test.program) i j ↔ Checks c W i

theorem protect (c : Source D E) (line : IsStrictTotalOrder {x // D x} (fun a b => E a.val b.val)) : Nonempty (Checked c) := by
  obtain ⟨t,h⟩ := uniformTest (r := fun i _ => D i) (checked c)
    (fun i j => by
      change Checks c standard (RawModel.standardModel.left (RawModel.standardModel.pair i j)) ↔ D i
      rw [RawModel.standardModel.left_pair]; exact standard_checks c line i)
  refine ⟨t,?_⟩
  intro N _ _ W R i j
  exact (h R i j).trans (by rw [R.left_pair])

namespace Checked
variable {c : Source D E} (g : Checked c)

def program : Source D E := { c with membership := g.test }

theorem inside [LinearOrder N] [Zero N] (R : RawModel W) (x : N) :
    Descent.inside W g.program.dom x ↔ Checks c W x := g.spec R x x

theorem linear [LinearOrder N] [Zero N] (R : RawModel W) :
    IsStrictTotalOrder {x // Descent.inside W g.program.dom x}
      (fun x y => W g.program.rel x.val y.val) := by
  let D := {x // Descent.inside W g.program.dom x}
  have laws (x y z : D) : Laws (W c.rel) x.val y.val z.val := by
    have ok (a : D) := (g.inside R _).mp a.property
    let m := max x.val (max y.val z.val)
    have big : Checks c W m := by
      unfold m
      rcases max_choice x.val (max y.val z.val) with h|h <;> rw [h]
      · exact ok x
      · rcases max_choice y.val z.val with e|e <;> rw [e]
        · exact ok y
        · exact ok z
    exact big.2 x.val (le_max_left _ _) y.val ((le_max_left _ _).trans (le_max_right _ _))
      z.val ((le_max_right _ _).trans (le_max_right _ _)) (ok x).1 (ok y).1 (ok z).1
  exact { irrefl := fun x => (laws x x x).1
          trans := fun x y z => (laws x y z).2.1
          trichotomous := fun x y h j => Subtype.ext ((laws x y x).2.2 h j) }

theorem arithmetic [Nonempty N] {D : (N → Prop) → Prop} (m : ModelOf paBase W D) :
    IsStrictTotalOrder {x // Descent.inside W g.program.dom x}
      (fun x y => W g.program.rel x.val y.val) := by
  obtain ⟨A,o,z,s,p,_⟩ := m.pa
  obtain ⟨_,u⟩ := m.existsSet
  obtain ⟨l,t,R,_⟩ := RawModel.of_raw A o z s p (m.ti_with u)
  exact g.linear R

/-- The finite check only discards points. Any proof of induction for the
original two indices applies even if nonstandard checks sometimes fail. -/
theorem induction [Nonempty N] {D : (N → Prop) → Prop} (m : ModelOf paBase W D)
    (h : Descent.OnDomain W D c.dom c.rel) : Descent.OnDomain W D g.program.dom g.program.rel := by
  obtain ⟨A,o,z,s,p,_⟩ := m.pa
  obtain ⟨_,u⟩ := m.existsSet
  obtain ⟨l,t,R,_⟩ := RawModel.of_raw A o z s p (m.ti_with u)
  apply (Descent.restrict_iff m _ _).mp
  intro P hp prog
  refine (Descent.restrict_iff m _ _).mpr h P hp (fun x pre => prog x (fun y lt => ?_))
  exact pre y ⟨((g.inside R _).mp lt.1).1, ((g.inside R _).mp lt.2.1).1,lt.2.2⟩

variable {U : Type} {V : Nat → U → U → Prop}

/-- The test in an arbitrary head uses the head's own comparison on numbers. -/
theorem head_inside (H : HeadData V) (i : Reduct.Num V) :
    let W := Eliminate.relation H
    Descent.inside W g.program.dom i ↔ Descent.inside W c.dom i ∧
      ∀ x, ¬W lessIndex i x → ∀ y, ¬W lessIndex i y → ∀ z, ¬W lessIndex i z →
      Descent.inside W c.dom x → Descent.inside W c.dom y → Descent.inside W c.dom z →
        Laws (W c.rel) x y z := by
  letI : Nonempty (Reduct.Num V) := ⟨(BareNumbers.numbers H).zero⟩
  have m := Bare.Reglue.arithmetic H
  obtain ⟨A,o,z,s,p,_⟩ := m.pa
  obtain ⟨_,u⟩ := m.existsSet
  obtain ⟨l,t,R,_⟩ := RawModel.of_raw A o z s p (m.ti_with u)
  intro W
  rw [g.inside R i]
  simp only [Checks, W, R.less, not_lt]

theorem head_edge (H : HeadData V) (i j : Reduct.Num V) :
    Eliminate.relation H g.program.rel i j ↔ Eliminate.relation H c.rel i j := Iff.rfl

theorem head (H : HeadData V) :
    IsStrictTotalOrder {x // Descent.inside (Eliminate.relation H) g.program.dom x}
      (fun x y => Eliminate.relation H g.program.rel x.val y.val) := by
  letI : Nonempty (Reduct.Num V) := ⟨(BareNumbers.numbers H).zero⟩
  exact g.arithmetic (Bare.Reglue.arithmetic H)

end Checked
end R5KProgram.Finite
