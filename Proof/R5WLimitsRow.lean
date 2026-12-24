import R5WLimitsStep

/-! What the same run selects at a successful or empty event. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

/-- Every current selection in the same fibre comes from this precise
schedule. The label may be arbitrary at other events. -/
theorem rows (run : P.run g) (b : E → Label M.toHeadData) (d : E → Num V → Old V) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let W := view V g
    let T := P.actual W
    (∀ e, (∃ y, (T e).candidate P.D (b e) y) → (T e).leastBad P.D (b e) ∨
      ∃ a, P.kept W a e ∧ b e = ↑a) →
    Output P.D P.p P.A T b d → ∀ e,
    (∀ i, d e i = NatPlus.wObj M.toHeadData) ∨
    (StrictAnti ((T e).key ∘ d e) ∧ (∀ i, P.picked W e (d e i) ∧ (T e).name (d e i) = b e) ∧
      ∀ z, P.picked W e z → (T e).name z = b e → ∃ i, d e i = z) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let W := view V g
  let T := P.actual W
  intro _ _ ok out e
  by_cases haveRow : ∃ y, (T e).candidate P.D (b e) y
  swap
  · exact .inl (fun i => (out e i _).mpr (.inr ⟨haveRow,rfl⟩))
  obtain ⟨u,_,q,_,fall,_⟩ := (Sheet.fixed ((P.table g).pool (b e))).column P.names P.h P.p e P.D P.adm haveRow
  have hit (i y) : d e i = y ↔ (greedy P.D P.p (T e) (b e)).Reach H P.A i y :=
    (out e i y).trans (or_iff_left fun z => z.1 haveRow)
  have eq : d e = u := funext fun i => (hit _ _).mpr ((q _ _).mpr rfl)
  obtain ⟨β,_,_,_,least⟩ := (P.table g).first P.h P.D P.adm
  have picked : P.picked W = Pick P.D P.p P.A T (P.kept W) :=
    (P.taken (β := β) run least).trans (pick_eq P.h P.p _ _ P.D least).symm
  rw [picked]
  refine .inr ⟨eq.symm ▸ fall,fun i => ?_,fun z sel nm => ?_⟩
  · have r : Occurs P.D P.p P.A (T e) (b e) (d e i) := ⟨i,(hit _ _).mp rfl⟩
    obtain ⟨v,c,ev⟩ := hit_bad P.h P.p _ _ _ P.D r
    refine ⟨?_,ev ▸ (c.2.1 ⊥).2⟩
    rcases ok e haveRow with l|⟨a,k,t⟩
    · exact .inl ⟨_,l,r⟩
    exact .inr ⟨a,k,t ▸ r⟩
  have same (a) (r : Occurs P.D P.p P.A (T e) a z) : ∃ i, d e i = z := by
    obtain ⟨v,c,ev⟩ := hit_bad P.h P.p _ _ _ P.D r
    have s : b e = a := nm.symm.trans (ev ▸ (c.2.1 ⊥).2)
    obtain ⟨i,u⟩ := r
    exact ⟨i,(hit _ _).mpr (s.symm ▸ u)⟩
  exact sel.elim (fun ⟨_,_,r⟩ => same _ r) (fun ⟨_,_,r⟩ => same _ r)
end R5WLimits
