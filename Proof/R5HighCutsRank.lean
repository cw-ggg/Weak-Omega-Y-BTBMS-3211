import OneYTruth.Gap.RankTransfer
import OneYTruth.Gap.HeadBackground

/-! Only subsets of the head's omega are used in the internal collapse. -/
set_option autoImplicit false
namespace OmegaY.PTO.Gap.Thin.RankTransfer
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Readback
open NatPlus (wObj)
variable {U N : Type} {V : ℕ → U → U → Prop} {W : ℕ → N → N → Prop}
  {D : (N → Prop) → Prop} {H : HeadData V}

def OldReals (H : HeadData V) (A : Num V → Prop) : Prop :=
  ∃ s : Old V, (∀ z, Mem (part V) z s → Mem (part V) z (wObj H)) ∧
    ∀ i, Mem (part V) (OldInduction.old H i) s ↔ A i

abbrev OldMinima (H : HeadData V) := Minima (OldReals H)

theorem OldReals.outer {A : Num V → Prop} (a : OldReals H A) : Reals V A := by
  obtain ⟨s,sub,h⟩ := a
  refine ⟨s.val,fun z m => (H.numbers _).mpr (sub ⟨z,H.closed s.property m⟩ m),?_⟩
  exact funext fun i => propext (h i)

theorem internalMin_iff (H : HeadData V) (r : Old V) (L : Num V → Num V → Prop)
    (edge : ∀ i j, Graph.Entry (part V) r (OldInduction.old H i) (OldInduction.old H j) ↔ L i j) :
    SetRank.Min (part V) (wObj H) r ↔ OldMinima H L := by
  constructor
  · rintro m A ⟨s,sub,h⟩ ⟨i,hi⟩
    obtain ⟨x,hx,b⟩ := m s sub ⟨_,(h i).mpr hi⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers H x (sub _ hx)
    exact ⟨j,(h j).mp hx,fun k l hk => b _ ((h k).mpr hk) ((edge k j).mpr l)⟩
  · rintro m s sub ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x (sub _ hx)
    obtain ⟨j,mj,b⟩ := m (fun i => Mem (part V) (OldInduction.old H i) s) ⟨s,sub,fun _ => Iff.rfl⟩ ⟨i,hx⟩
    refine ⟨OldInduction.old H j,mj,?_⟩
    intro z hz l
    obtain ⟨k,rfl⟩ := NatPlus.numbers H z (sub _ hz)
    exact b k ((edge k j).mp l) hz

theorem rankOld (H : HeadData V) (p : BareRun.Binary) (L : Num V → Num V → Prop)
    (defn : ∀ x y, p.eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y) ↔ L x y)
    (h : OldMinima H L) :
    ∃ f b : Old V, (∀ i : Num V, ∃ y, Mem (part V) y b ∧
      Graph.Entry (part V) f (OldInduction.old H i) y) ∧
      ∀ i y, Graph.Entry (part V) f (OldInduction.old H i) y → ∀ u, Mem (part V) u y ↔
        ∃ j, L j i ∧ Graph.Entry (part V) f (OldInduction.old H j) u := by
  obtain ⟨r,e⟩ := TestGraphs.relation H.model p (wObj H)
  have edge (i j : Num V) :
      Graph.Entry (part V) r (OldInduction.old H i) (OldInduction.old H j) ↔ L i j := by
    rw [e,and_iff_right (NatPlus.mem H i),and_iff_right (NatPlus.mem H j),defn]
  obtain ⟨f,b,t,u⟩ := SetRank.collapse H.model ((internalMin_iff H r L edge).mpr h)
  refine ⟨f,b,fun i => t _ (NatPlus.mem H i),?_⟩
  intro i y hy z
  rw [u _ _ hy]
  simp only [BareRun.exists_num,edge]

namespace Placement
variable (P : Placement H W D)

/-- The transitive inclusion uses the placement's actual map. -/
noncomputable def oldInclusion : Inclusion (HeadBackground.inner H P.e) P.B where
  map := P.map
  nums := P.nums
  pairs x y := P.pair _ _ _ ((HeadBackground.head H.model).pair_spec x y)
  mem := P.mem
  transitive := P.down

/-- Changing arithmetic coordinates preserves the complete predecessor equation. -/
theorem collapseOld (p : BareRun.Binary) (L : Num V → Num V → Prop) (R : N → N → Prop)
    (defn : ∀ x y, p.eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y) ↔ L x y)
    (agree : ∀ x y, L (P.e x) (P.e y) ↔ R x y) (h : OldMinima H L) :
    Nonempty ((HeadBackground.inner H P.e).Collapse R) := by
  obtain ⟨f,b,t,l⟩ := rankOld H p L defn h
  refine ⟨⟨f,b,?_,?_⟩⟩
  · intro x
    obtain ⟨a,m,v⟩ := t (P.e x)
    exact ⟨a,m,(HeadBackground.row H P.e f x a).mpr v⟩
  intro x a ax u
  refine (l (P.e x) a ((HeadBackground.row H P.e f x a).mp ax) u).trans ?_
  constructor
  · rintro ⟨i,lt,v⟩
    obtain ⟨y,rfl⟩ := P.e.surjective i
    exact ⟨y,(agree y x).mp lt,(HeadBackground.row H P.e f y u).mpr v⟩
  rintro ⟨y,lt,v⟩
  exact ⟨P.e y,(agree y x).mpr lt,(HeadBackground.row H P.e f y u).mp v⟩

include P in
theorem liftOld (d : Option ℕ) (r : ℕ)
    (h : OldMinima H (Declared.padded (Eliminate.relation H) d r)) :
    Induct D (Declared.padded W d r) := by
  obtain ⟨k⟩ := P.collapseOld (comparison d r) _ _ (reads H d r) (P.padded d r) h
  exact P.oldInclusion.lift k P.source
end Placement

#print axioms rankOld
#print axioms Placement.liftOld
end OmegaY.PTO.Gap.Thin.RankTransfer
