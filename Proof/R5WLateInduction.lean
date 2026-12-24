import R5WLateDeck
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

def AllDecks (P : Setup (events F D) M.toHeadData n K S) :=
  ∀ t, (∃ u, middle F < u ∧ u < t) → Nonempty (Deck P t)

theorem read_pre (P : Setup (events F D) M.toHeadData n K S) (g : U) :
    Def V {(events F D).code} (fun u => middle F < u → ∀ b, Window b (pre P g u)) := by
  let C := events F D
  let H := M.toHeadData
  have a : Term {C.code} C.code := .inl rfl
  refine ((C.le (g := id) (h := fun _ => middle F) a (.const _)).neg.congr
    (fun _ => not_le)).imp (HullTriangle.allOld H ?_)
  intro Y Δ π m b d
  refine HullTriangle.exOld H ?_
  intro Z Θ ρ k s u
  refine HullTriangle.allOld H ?_
  intro W Λ σ l x r
  refine (Def.mem r ((k.trans l).term d)).imp ((Def.mem r (l.term u)).iff ?_)
  apply (base_def P g).comp (fun z => (π (ρ (σ z)),x z))
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact r
  obtain rfl : j = C.code := h
  exact (m.trans (k.trans l)).term a

variable (run : P.run g) (fr : P.Frozen (view V g)) (inputs : ∀ i, Inputs M P i)
  (init : Test M.toHeadData {old} (P.picked (view V g) (middle F))) (covers : AllDecks P)
include run fr inputs init covers

theorem all_pre : ∀ u, middle F < u → Test M.toHeadData {old} (pre P g u) := by
  have d (u) : Def V {old} (pre P g u) := by
    apply (base_def P g).comp (fun x => (u,x))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact .inl rfl
    obtain rfl : j = (events F D).code := h
    exact Term.const ((events F D).code u)
  suffices ok : ∀ u, middle F < u → ∀ b, Window b (pre P g u) from
    fun u l => Test.unary (d u) (ok _ l)
  apply (stamped F D).induction M.toHeadData (read_pre P g)
  intro t ih l
  by_cases ne : ∃ u, middle F < u ∧ u < t
  · obtain ⟨A⟩ := covers t ne
    exact (A.base run fr inputs init (fun u m h => Test.unary (d u) (ih _ h m)) l).window
  exact (init.congr (Q := pre P g t) fun y => (and_iff_left
    (fun u m h => (ne ⟨u,m,h⟩).elim)).symm.trans (cut run l y).symm).window

theorem later : R5WWindows.Paid P g := by
  intro t l ne many small
  have lo : middle F < t := by
    rcases l with ⟨x,rfl⟩|rfl <;> exact by_row F (by simp [row,R5WChart.middle,paid,R5WChart.last,R5WChart.single,site])
  obtain ⟨A⟩ := covers t (many _ lo)
  exact paid_ready run l ne many small (A.rows run fr inputs init
    (fun _ m _ => all_pre run fr inputs init covers _ m))
end R5WLate
