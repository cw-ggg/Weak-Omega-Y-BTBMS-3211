import R5HighPayOrder
import R5WChooseTransfer

/-! 极限取迹只看有候选的全部早切。未定义列的填充值不进入取迹条件。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R5WDescent R5HighCuts R5WChoose R4Forest Fusion
open R5HighFuse (Base Trace Pairs)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {T : E → Fibre H K S} {C : Events V E}
  {β : E → Label H} {d : E → Num V → Old V}

def Limits (H : HeadData V) (d : E → Num V → Old V) (valid : E → Prop) : Prop :=
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    (∀ g, g < t → valid g) → ∀ a, Trace a (Pairs H (Fusion.Graph (fun g : Set.Iio t => d g.val)))

theorem Limits.close (B : Base H) (r : Readable C d) {valid : E → Prop}
    (tr : Limits H d valid) (t : E) (ne : Nonempty (Set.Iio t))
    (many : ∀ g, g < t → ∃ u, g < u ∧ u < t) (all : ∀ g, g < t → valid g)
    (v : Num V → Old V) (read : ∀ i, Fusion.Graph (fun g : Set.Iio t => d g.val) i (v i)) :
    Admissible H v := by
  obtain ⟨F,w⟩ := before H r t
  obtain ⟨g,dom,e⟩ := B.sequence _ w.graph (tr t ne many all) (fun i =>
    ⟨v i,read i,fun _ h => graph_unique h (read i)⟩)
  exact ⟨g,dom,fun i y => (e i y).trans ⟨graph_unique (read i),fun eq => eq ▸ read i⟩⟩

def WindowTrace (P : Inputs H) (T : E → Fibre H K S) (β : E → Label H) : Prop :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    (∀ g, g < t → ∃ v, (T g).candidate P.D (β g) v) → ∀ a,
      Trace a (Pairs H (fun i y => ∃ u : Set.Iio t, ∀ g : Set.Iio t, u ≤ g →
        (greedy P.D P.p (T g.val) (β g.val)).Reach H P.A i y))

theorem limits (P : Inputs H) (B : Base H) (w : Sheet C T β) (tr : ChoiceTrace P T)
    (win : WindowTrace P T β) (d : E → Num V → Old V) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    Limits H d (fun g => Best (T g) P.D P.p.rank (β g) (d g)) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro t ne many all a
  obtain ⟨f,_,h⟩ := choose P B w tr
  have step (g : Set.Iio t) (i y) :
      (greedy P.D P.p (T g.val) (β g.val)).Reach H P.A i y ↔ d g.val i = y := by
    have b := all _ g.property
    obtain ⟨opt,e⟩ := h g.val ⟨_,b.valid⟩
    rw [e,R5WChoose.unique P.h P.p _ _ P.D P.adm _ _ opt b]
  have l := win t ne many (fun g lt => ⟨_,(all g lt).valid⟩) a
  simp only [step] at l
  exact l

#print axioms limits
end R5HighPay
