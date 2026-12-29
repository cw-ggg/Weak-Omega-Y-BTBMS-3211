import R5HighFuseHead
import R5WDescentInitial

/-! 固定终值关系的局部取迹。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {C : Events V E} {d : E → Num V → Old V}

def Trace (a : Old V) (P : Old V → Prop) :=
  ∃ s, ∀ z, Mem (part V) z s ↔ Mem (part V) z a ∧ P z

def Pairs (H : HeadData V) (P : Num V → Old V → Prop) (z : Old V) :=
  ∃ n y, Graph.Pair (part V) z (OldInduction.old H n) y ∧ P n y

theorem Base.sequence (B : Base H) (P : Num V → Old V → Prop)
    (p : Def V (up {nat} old) (fun z => P z.1 z.2))
    (trace : ∀ a, Trace a (Pairs H P)) (ok : ∀ n, ∃! y, P n y) :
    ∃ g : Old V, Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
      ∀ n y, Graph.Entry (part V) g (OldInduction.old H n) y ↔ P n y := by
  obtain ⟨b,hB⟩ := B.collect P p (fun n => (ok n).exists)
  obtain ⟨a,ha⟩ := TestGraphs.product H.model (NatPlus.wObj H) b
  obtain ⟨g,spec⟩ := trace a
  have entries (n : Num V) (y : Old V) :
      Graph.Entry (part V) g (OldInduction.old H n) y ↔ P n y := by
    constructor
    · rintro ⟨z,m,h⟩
      obtain ⟨_,j,w,r,t⟩ := (spec z).mp m
      obtain ⟨l,rfl⟩ := r.injective h
      obtain rfl := OldInduction.old_inj H l
      exact t
    intro py
    obtain ⟨x,m,px⟩ := hB n
    obtain rfl : x = y := (ok n).unique px py
    obtain ⟨z,q⟩ := Image.pair H.model (OldInduction.old H n) x
    have e := (ha z).mpr ⟨_,NatPlus.mem H n,x,m,q⟩
    exact ⟨z,(spec z).mpr ⟨e,n,x,q,px⟩,q⟩
  refine ⟨g,⟨?_,?_⟩,entries⟩
  · intro z m
    obtain ⟨_,n,y,q,_⟩ := (spec z).mp m
    exact ⟨_,y,NatPlus.mem H n,q⟩
  intro z mz
  obtain ⟨n,rfl⟩ := NatPlus.numbers H z mz
  obtain ⟨y,py,u⟩ := ok n
  exact ⟨y,(entries n y).mpr py,fun w l => u w ((entries n w).mp l)⟩

def Windows (H : HeadData V) (d : E → Num V → Old V) :=
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    ∀ a, Trace a (Pairs H (Fusion.Graph (fun g : Set.Iio t => d g.val)))

theorem Base.closed (B : Base H) (m : Stamped C) (r : Readable C d) (tr : Windows H d) :
    ClosedAtLimits H d := by
  intro t ne many _ v read
  obtain ⟨F,w⟩ := r.before H m t
  obtain ⟨g,dom,e⟩ := B.sequence _ w.graph (tr t ne many) (fun i =>
    ⟨v i,read i,fun _ h => graph_unique h (read i)⟩)
  exact ⟨g,dom,fun n y => (e n y).trans ⟨graph_unique (read n),fun eq => eq ▸ read n⟩⟩

end R5HighFuse
