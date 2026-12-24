import R5WDescentInitial
import R5WLogicLocal
import R5WLogicFusion

/-! Trace an actual first-successor relation, allowing irrelevant entries.
Handle cofinal runs separately, without placing any graph in that level. -/
set_option autoImplicit false
namespace R5WDescent
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest Fusion R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {i : ℕ} {ex : Bool} [LinearOrder E] {C : Events V E}
  {d : E → Num V → Old V} {N : Num V} {x j : U}

/-- Single-valued on numerical inputs and old outputs suffices. No bound
on the range and no cleanliness of the ambient relation are required. -/
theorem first_records (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : PacketTower.Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    {v : Num V → Old V} (read : ∀ (n : Num V) (y : Old V), Graph.Entry V x n.val y.val ↔ v n = y) :
    Admissible M.toHeadData v := by
  let H := M.toHeadData
  have code : Term {nat} (nat (V := V)) := .inl rfl
  have small : Eval V {nat} old v :=
    (Def.entry (Term.const x) (code.fst old) (Term.snd _ _)).congr fun z => read z.1 z.2
  obtain ⟨B,bd⟩ := R4ReverseRecursion.collect M names (fun n y => v n = y) small
    (fun n => ⟨_,rfl⟩)
  obtain ⟨P,prod⟩ := TestGraphs.product H.model (NatPlus.wObj H) B
  obtain ⟨t,inc,sub⟩ := first_trace M names D mj sj mx P
  have hit (n) (y : Old V) : Graph.Entry (part V) t (OldInduction.old H n) y ↔ v n = y := by
    constructor
    · intro e
      obtain ⟨z,m,p⟩ := (Image.entry_part H _ _ _).mp e
      exact (read n y).mp ⟨z,sub z m,p⟩
    rintro rfl
    obtain ⟨w,m,e⟩ := bd n
    obtain ⟨z,p⟩ := Image.pair H.model (OldInduction.old H n) (v n)
    have bound := (prod z).mpr ⟨_,NatPlus.mem H n,_,e.symm ▸ m,p⟩
    obtain ⟨a,ma,q⟩ := (read n (v n)).mpr rfl
    have eq := (HeadBackground.base H).pair_eq ((Image.pair_part H _ _ _).mp p)
    have eq' := (HeadBackground.base H).pair_eq q
    exact ⟨z,inc _ bound ((eq'.trans eq.symm) ▸ ma),p⟩
  have fr : ∀ k, (Graph.entry 7 0 5).free false k → k = 0 ∨ k = 5 ∨ 6 ≤ k := by
    intro k l
    have := Pure.entry_slots 7 0 5 k l
    omega
  have fn (n) (m : Mem (part V) n (NatPlus.wObj H)) :
      ∃ y, ∀ z, Graph.Entry (part V) t n z ↔ z = y := by
    obtain ⟨k,rfl⟩ := NatPlus.numbers H n m
    exact ⟨_,fun z => (hit k z).trans eq_comm⟩
  obtain ⟨g,onD,eq⟩ := Image.graph H.model _ (Pure.entry_matrix 7 0 5) fr
    (fun _ => t) _ (Graph.Entry (part V) t)
    (by intro _ _; simp (disch := decide) only [Graph.entry_real,update_self,update_of_ne]) fn
  exact ⟨g,onD,fun n y => (eq _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (hit n y))⟩

/-- Avoid using a declared well-order as input to its own validity argument. -/
theorem first_path_raw (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : PacketTower.Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j)) (real : RealObj V x)
    (domCode : Option ℕ) (r : ℕ)
    (desc : Descent.Path (Tests V) (Descent.restrict (Tests V) domCode r) (Reduct.read V x))
    (lin : IsStrictTotalOrder {z // Descent.inside (Tests V) domCode z}
      (fun z w => Tests V r z.val w.val)) :
    letI := numOrder M.toHeadData
    ∃ f : Num V → Num V, Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f) ∧
      (∀ v, Admissible M.toHeadData v → Admissible M.toHeadData (v ∘ f)) ∧
      (∀ n y, Descent.At (Tests V) (Reduct.read V x) n y ↔ f n = y) ∧
      (∀ n, Descent.inside (Tests V) domCode (f n)) ∧
      ∀ n m, n < m → Tests V r (f m) (f n) := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨f,_,w,e⟩ := path_raw names domCode r ⟨x,real,rfl⟩ desc lin
  let b : Old V := ⟨x,first_reals M names D mj sj mx real⟩
  obtain ⟨_,a⟩ := R5WLogic.decode names b w
  exact ⟨f,precomp H a (numeral_graph H),fun _ t => precomp H a t,w,e⟩

/-- Two sufficient alternatives at each actual limit. The first does not
place the history in any small level. In the second, only the final query
relation on numerical inputs and old outputs must occur at the first successor. -/
theorem localClosure (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)

    (casesAt : ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → Admissible M.toHeadData (d g)) →
      (∃ B : Events V (Set.Iio t), Nonempty (Unbounded M.toHeadData B) ∧
        Readable B (fun g => d g.val)) ∨
      ∃ (N : Num V) (D : PacketTower.Data M.toHeadData (i+1) N) (j x : U),
        Levels.Through V D.c j ∧ Levels.Before V M.height j ∧ Mem V x (D.L j) ∧
        ∀ (n : Num V) (y : Old V), Graph.Entry V x n.val y.val ↔
          Fusion.Graph (fun g : Set.Iio t => d g.val) n y) :
    ClosedAtLimits M.toHeadData d := by
  intro t ne many oldG v read
  rcases casesAt t ne many oldG with ⟨B,⟨F⟩,r⟩|⟨N,D,j,x,mj,sj,mx,r⟩
  · obtain ⟨e,eq⟩ := F.uniform M names r (fun n => ⟨_,read n⟩)
    have same : d e.val = v := funext fun n => graph_unique
      (d := fun g : Set.Iio t => d g.val) ⟨e,fun g l => congrFun (eq g l) n⟩ (read n)
    exact same ▸ oldG _ e.property
  apply first_records M names D mj sj mx
  intro n y
  exact (r n y).trans ⟨fun q => graph_unique (read n) q,fun e => e ▸ read n⟩

#print axioms first_records
#print axioms first_path_raw
#print axioms localClosure
end R5WDescent
