import R5HighPayTerminal
import R5HighUpNamed
import R5WSeedBlocks

/-! 同一底表的两个独立接口。初始一空出口提供零名候选。
    后续运行只依赖表及局部规则，不能使用初池坏性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighPay
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R5WDescent R5HighCuts R4Forest RankTransfer
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle signature Solves)
open R5HighUp (oldGraph Ready Checks baseOf namedBase)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k n : ℕ}

structure Opening (H : HeadData V) where
  input : Inputs H
  K : Type
  S : Type
  L : Type
  J : Type
  [keys : LinearOrder K]
  [sizes : LinearOrder S]
  [closedKeys : LinearOrder L]
  [closedSizes : LinearOrder J]
  first : Fibre H K S
  closed : Table (Old V) Unit L J

attribute [instance] Opening.keys Opening.sizes Opening.closedKeys Opening.closedSizes

namespace Opening
variable (o : Opening H)

def Bad : Prop :=
  letI := numOrder H
  letI := numBot (H := H) o.input.h
  ∃ a v, o.first.candidate o.input.D a v

/-- 从闭根最小坏列和单项孩子记录直接取得底表零名候选。 -/
theorem bad (names : BareRun.Named H) {u : Num V → Old V}
    (kids : R5WSeed.Children H o.closed o.first u) :
    letI := numOrder H
    letI := numBot (H := H) o.input.h
    o.closed.candidate o.input.D () u → (∀ i, o.closed.selected o.input.D (u i)) → o.Bad := by
  letI := numOrder H
  letI := numBot (H := H) o.input.h
  intro cand sel
  obtain ⟨v,q,_⟩ := R5WSeed.zero_pool names o.input.h kids o.input.D o.input.adm cand sel
  exact ⟨↑(zero H),v,q⟩

/-- 在同一底表上执行。这里的假设逐项列于 `Run`，没有任何池的坏性要求。 -/
def Continues (m k : ℕ) : Prop :=
  ∃ (E : Type) (_ : LinearOrder E) (C : Events V E) (T : E → Fibre H o.K o.S) (first : E),
    T first = o.first ∧ Nonempty (Run o.input C T o.closed first m k)

theorem good (B : R5HighFuse.Base H) {m : ℕ} (h : o.Continues m k) : ¬o.Bad := by
  obtain ⟨E,l,C,T,f,eq,⟨r⟩⟩ := h
  letI := l
  intro a
  apply r.noSeed B
  unfold Seed
  rw [eq]
  exact a
end Opening

/-- 所有行先于模型指定。共同参数为旧自然数上的实际终词降列图。 -/
structure Case (P : Tables k (n+6)) where
  B : Base
  ready : Ready B
  checks : Checks B (k+1) n
  z : Obj B
  graph : oldGraph B (k+1) n z
  rows : Obj B → Oracle k (n+6) B
  storage : R5HighAux.Old.Stored B rows
  equations : ∀ y, Solves P y (rows y)

variable {P : Tables k (n+6)}
  (o : ∀ x : Case P, Opening x.B.H)
  (root : ∀ x, (o x).Bad) (flow : ∀ x, (o x).Continues (n+1) k)
include root flow

theorem noGraph (B : Base) (r : Ready B) (t : Checks B (k+1) n)
    (T : Obj B → Oracle k (n+6) B) (s : R5HighAux.Old.Stored B T)
    (eq : ∀ y, Solves P y (T y)) (z : Obj B) : ¬ oldGraph B (k+1) n z := by
  intro d
  let x : Case P := ⟨B,r,t,z,d,T,s,eq⟩
  exact (o x).good ⟨r.names,r.hc,r.vl,r.no⟩ (flow x) (root x)

open SetTree.Build.Relative
variable {N R A : Type} [Nonempty N] [Nonempty R] [Nonempty A] [LinearOrder A]
  {C : Aux.Frame k (n+7) 2 N R A} {D : SetTree.Arithmetic C.test C.sets}

theorem noFalling (g : Aux.Good C (signature P)) (t : Tall D) :
    ¬ R5HighUp.Falling (baseOf g D).H (k+1) n := by
  let B := baseOf g D
  have check : Checks (namedBase B) (k+1) n := by
    intro i h
    unfold namedBase
    dsimp only
    rw [R5HighUp.tests]
    exact R5HighUp.transferTest g (((R5HighUp.oldClass g D).inside g).placement g) h
  obtain ⟨T,s,eq⟩ := R5HighUp.namedPack g t
  rintro ⟨q,⟨z,sub,read⟩,path⟩
  apply noGraph o root flow _ (R5HighUp.ready g t) check T s eq z
  apply R5HighUp.graph_named
  refine ⟨sub,?_⟩
  rw [← funext (fun i => propext (read i))] at path
  exact path

/-- 只对真实旧截面先取极小。 -/
theorem minima (g : Aux.Good C (signature P)) (t : Tall D) :
    let H := (baseOf g D).H
    let Q := R5HighUp.restricted (k+1) n
    OldMinima H (Declared.padded (Eliminate.relation H) Q.dom Q.rel) := by
  intro H Q
  letI : Nonempty (Num (baseOf g D).V) := ⟨(BareNumbers.numbers H).zero⟩
  have pa := OldReals.aca H
  exact Readback.minima pa (Declared.induction pa
    (R5HighUp.project (k+1) n pa (noFalling o root flow g t)))

theorem induct : R5HighUp.InductionIn (signature P) (R5HighUp.restricted (k+1) n) := by
  intro N R A _ _ _ _ B g
  obtain ⟨D⟩ := g.arithmetic
  rcases dichotomy D with t|⟨a,h⟩
  · exact (((R5HighUp.oldClass g D).inside g).placement g).liftOld _ _ (minima o root flow g t)
  exact R5HighUp.firstInduct g h (k+1) n

theorem upper : R5TriProbe.R (R5TriProbe.child (k+1) n) <
    rho (child (OmegaY.PTO.root (k+2)) (2*n+60)) := R5HighUp.upper (induct o root flow)

#print axioms minima
#print axioms upper
end R5HighPay
