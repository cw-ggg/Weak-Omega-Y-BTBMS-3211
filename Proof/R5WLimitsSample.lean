import R5WLimitsTrace

/-! A sample needs only selection bits of a fixed name on each old set. -/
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

theorem eventual_set (H : HeadData V) (b r : Old V) :
    letI := numOrder H
    ∃ s : Old V, ∀ y, Mem (part V) y b →
      (Mem (part V) y s ↔ ∃ k, ∀ i, k ≤ i → At H r i y) := by
  letI := numOrder H
  let q := bounded 9 6 (.neg (bounded 10 6 (.and (.neg (bel 10 9)) (.neg (Graph.entry 7 10 0)))))
  have m : Matrix false q := .bd _ _ (by decide) (.neg (.bd _ _ (by decide)
    (.both (.neg (.mem _ _)) (.neg (Pure.entry_matrix _ _ _)))))
  have fr : ¬ q.free false 2 := by
    have := Pure.entry_slots 7 10 0 2
    simp only [q,bounded,bel,free,forall_const]
    grind
  let σ := update (update (fun _ => b) 6 (NatPlus.wObj H)) 7 r
  obtain ⟨s,t⟩ := H.model.separate q m fr σ (fun _ _ => False)
  simp (disch := decide) only [σ,q,bounded,bel,Graph.entry_real,Real,update_self,update_of_ne] at t
  refine ⟨s,fun y my => ?_⟩
  rw [t,and_iff_right my]
  constructor
  · rintro ⟨x,mx,a⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H x mx
    exact ⟨k,fun i l => Classical.byContradiction fun no => a ⟨_,NatPlus.mem H i,l.not_gt,no⟩⟩
  rintro ⟨k,t⟩
  refine ⟨_,NatPlus.mem H k,?_⟩
  rintro ⟨x,mx,a,b⟩
  obtain ⟨i,rfl⟩ := NatPlus.numbers H x mx
  exact b (t i (le_of_not_gt a))

def Sample (M : Thin.Model true (n+1) V) {C : Events V E}
    (P : Setup C M.toHeadData n K S) (g : U) (t : E) (a : Label M.toHeadData)
    (p : Num V → Set.Iio t) :=
  OnSquares M (fun x y => ∃ i, OldInduction.old M.toHeadData i = x ∧
    P.picked (view V g) (p i).val y ∧ (P.raw (p i).val).name y = a)

def Cofinal (H : HeadData V) {t : E} (p : Num V → Set.Iio t) :=
  letI := numOrder H
  ∀ u, u < t → ∃ k, ∀ i, k ≤ i → u ≤ (p i).val

theorem sample_window (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    {t : E} (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (a : Label M.toHeadData) (p : Num V → Set.Iio t) (cof : Cofinal M.toHeadData p)
    (test : Sample M P g t a p) (b : Old V) :
    Window b (fun y => (P.actual (view V g) t).member y ∧ (P.raw t).name y = a) := by
  let H := M.toHeadData
  letI := numOrder H
  let W := view V g
  obtain ⟨z,h⟩ := Image.double H.model b (NatPlus.wObj H)
  obtain ⟨u,l⟩ := PairLex.unionSet H.model z
  obtain ⟨r,c⟩ := OnSquares.restrict test u
  obtain ⟨s,v⟩ := eventual_set H b r
  refine ⟨s,fun y m => ?_⟩
  have atR (i) : At H r i y ↔ P.picked W (p i).val y ∧ (P.raw (p i).val).name y = a := by
    have left := (l _).mpr ⟨_,(h _).mpr (.inr rfl),NatPlus.mem H i⟩
    have right := (l _).mpr ⟨_,(h _).mpr (.inl rfl),m⟩
    rw [At,c,and_iff_right left,and_iff_right right]
    exact ⟨fun ⟨j,ej,p⟩ => (OldInduction.old_inj H ej) ▸ p,fun q => ⟨i,rfl,q⟩⟩
  rw [v y m]
  constructor
  · rintro ⟨j,f⟩
    have mem : (P.actual W t).member y := by
      apply (P.inter run t ne y).mpr
      intro e s
      obtain ⟨k,d⟩ := cof e s
      exact prior_pick M P run (d (max j k) (le_max_right ..)) _
        ((atR _).mp (f _ (le_max_left ..))).1
    obtain ⟨e,q⟩ := settles run cuts t ne many _ mem
    obtain ⟨k,d⟩ := cof _ e.property
    have eq : (P.raw (p (max j k)).val).name y = (P.raw t).name y :=
      (q _ (d _ (le_max_right ..))).1
    exact ⟨mem,eq.symm.trans ((atR _).mp (f _ (le_max_left ..))).2⟩
  rintro ⟨mem,nm⟩
  obtain ⟨e,q⟩ := settles run cuts t ne many _ mem
  obtain ⟨k,d⟩ := cof _ e.property
  exact ⟨k,fun i h => (atR _).mpr ⟨(P.inter run t ne y).mp mem _ (p i).property,
    (q (p i) (d i h)).1.trans nm⟩⟩
end R5WLimits
