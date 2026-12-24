import R5WInternalSeal
import R5WSeedOld

/-! Read the replacement old graph using one certified decoder on the entire
number sort. Neither a first successor level nor preservation of reals is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WInternal
open R5WCode OneY.PairPTO.ACA R5KProgram OmegaY.PTO OmegaY.PTO.Gap Thin Reduct R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {m k : Nat} {D : Decoder m} {T : BitTest (good m)}

def Marked {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (D : Decoder m) (x : N) :=
  W (indexOf D.audit.program) x x ∧ Physical R m x ∧
    ∃ i, i ≠ R.zero ∧ W (indexOf D.history.program) i i ∧ value D R i = x

theorem marked (c : Certified D T) {N : Type} [LinearOrder N] [Zero N]
    {W : Nat → N → N → Prop} (R : RawModel W) (x : N) : D.vertex W x ↔ Marked R D x := by
  refine ⟨fun v => ⟨v.1,c.vertex R v⟩,?_⟩
  rintro ⟨a,_,i,ne,h,e⟩
  exact ⟨a,i,mt (R.zero_graph _ _).mp ne,h,(value_graph D R _ _).mpr e.symm⟩

def NoOld (D : Decoder m) (k : Nat) :=
  ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true k V), BareRun.Named M.toHeadData →
    ∀ [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)),
      ¬ ∃ d : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d) ∧
        (∀ i, Marked R D (d i)) ∧ ∀ i j, i < j → Earlier R (d j) (d i)

theorem named_arithmetic {H : HeadData V} (names : BareRun.Named H) :
    ∃ (_ : LinearOrder (Num V)) (_ : Zero (Num V)), Nonempty (RawModel (Tests V)) := by
  have eq : Eliminate.relation H = Tests V := funext fun j => funext fun x => funext fun y =>
    propext (names.ok j x y)
  rw [← eq]
  exact arithmetic H

theorem num_lt {H : HeadData V} (names : BareRun.Named H) (i j : Num V) :
    Tests V lessIndex i j ↔ (letI := numOrder H; i < j) := by
  letI := numOrder H
  obtain ⟨_,law,_⟩ := names.arithmetic
  exact law.agree i j

theorem safe_iff (c : Certified D T) (line : D.Linear) : D.SafeWords k ↔ NoOld D k := by
  rw [R5WSeed.safe_iff_old line]
  constructor
  · intro no U V M names l z R
    rintro ⟨d,ad,v,desc⟩
    have ok i := (marked c R _).mpr (v i)
    refine no V M names ⟨d,ad,ok,fun i j lt => (c.edge R (ok j) (ok i)).mpr (desc i j ?_)⟩
    exact (congrFun (congrFun R.less i) j).mp ((num_lt names i j).mpr lt)
  · intro no U V M names
    obtain ⟨l,z,⟨R⟩⟩ := named_arithmetic names
    rintro ⟨d,ad,v,desc⟩
    refine no V M names R ⟨d,ad,fun i => (marked c R _).mp (v i),fun i j lt =>
      (c.edge R (v j) (v i)).mp (desc i j ((num_lt names i j).mp ?_))⟩
    rw [R.less]
    exact lt

theorem layer_iff (m k : Nat) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ NoOld D k := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨T⟩ := test m
    obtain ⟨E,r,c,line⟩ := refineDecoder D T
    exact ⟨E,T,c,line,(safe_iff c line).mp (r.safe h)⟩
  · rintro ⟨D,T,c,line,h⟩
    exact ⟨D,(safe_iff c line).mpr h⟩

theorem iso_cofinal (h : ∀ n, ∃ m k, n ≤ m ∧ ∃ (D : Decoder m) (T : BitTest (good m)),
    Certified D T ∧ D.Linear ∧ NoOld D k) : Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WCode.iso_cofinal
  intro n
  obtain ⟨m,k,l,d⟩ := h n
  exact ⟨m,k,l,(layer_iff m k).mpr d⟩
end
end R5WInternal
