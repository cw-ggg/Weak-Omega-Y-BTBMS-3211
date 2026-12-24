import R5WLogicFusion
import R5WLogicSample
import R5WDescentEvents

/-! Sufficient conditions at each individual non-isolated event of the
issued history. The three cases may vary along the history. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open PacketTower R5WDescent R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {i : ℕ}
  {ex : Bool} [LinearOrder E] {d : E → Num V → Old V}

def Sampled (M : Model ex i V) (d : E → Num V → Old V) :=
  ∃ (N : Num V) (D : Data M.toHeadData (i+1) N) (j x : U),
    Levels.Through V D.c j ∧ Levels.Before V M.height j ∧ Mem V x (D.L j) ∧
    ∃ (p : Num V → E) (r : Num V → Old V),
      (letI := numOrder M.toHeadData
       ∀ e, ∃ k, ∀ l, k ≤ l → e ≤ p l) ∧
      (∀ n (y : Old V), Graph.Entry V x n.val y.val ↔ r n = y) ∧
      ∀ k, Represents M.toHeadData (r k) (d (p k))

theorem close_sample (M : Model ex i V) (s : Sampled M d)
    (v : Num V → Old V) (read : ∀ n, Fusion.Graph d n (v n)) : Admissible M.toHeadData v := by
  obtain ⟨_,D,_,_,mj,sj,mx,p,r,more,q,row⟩ := s
  have total : ∀ n, ∃! y, Fusion.Graph d n y := fun n =>
    ⟨_,read n,fun _ h => graph_unique h (read n)⟩
  obtain ⟨w,adm,hw⟩ := sampled_fusion M D mj sj mx p more r q row total
  have eq : w = v := funext fun n => graph_unique (hw n) (read n)
  exact eq ▸ adm

def LocalCase (M : Model ex i V) (d : E → Num V → Old V) :=
  Sampled M d ∨ (∃ B : Events V E, Nonempty (Unbounded M.toHeadData B) ∧ Readable B d) ∨
  ∃ (N : Num V) (D : Data M.toHeadData (i+1) N) (j x : U),
    Levels.Through V D.c j ∧ Levels.Before V M.height j ∧ Mem V x (D.L j) ∧
    ∀ (n : Num V) (y : Old V), Graph.Entry V x n.val y.val ↔ Fusion.Graph d n y

theorem close_limits (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (casesAt : ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → Admissible M.toHeadData (d g)) →
      LocalCase M (fun g : Set.Iio t => d g.val)) : ClosedAtLimits M.toHeadData d := by
  intro t ne many oldRows v read
  rcases casesAt t ne many oldRows with sampled|⟨B,⟨F⟩,r⟩|⟨_,D,_,_,mj,sj,mx,r⟩
  · exact close_sample M sampled v read
  · obtain ⟨e,eq⟩ := F.uniform M names r (fun n => ⟨_,read n⟩)
    have same : d e.val = v := funext fun n => graph_unique
      (d := fun g : Set.Iio t => d g.val) ⟨e,fun g l => congrFun (eq g l) n⟩ (read n)
    exact same ▸ oldRows _ e.property
  exact first_sequence M D mj sj mx v fun n y => (r n y).trans
    ⟨fun q => graph_unique (read n) q,fun e => e ▸ read n⟩

#print axioms close_sample
#print axioms close_limits
end R5WLogic
