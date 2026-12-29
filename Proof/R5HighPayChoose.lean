import R5HighPayKeep
import R5HighCutsEvents
import R5HighFuseTransfer

/-! 把逐格的有限运行关系取迹，给出初始列及持续保留列。
    不对任意外部数列作封闭假设。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock R5WDescent R5HighCuts BoundedDef R5WChoose R4Forest
open R5HighFuse (Base Windows Trace Pairs)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {T : E → Fibre H K S} {c : Carrier T}
  {β : E → Label H} {C : Events V E} {F : O H → E → Prop}
  (P : Inputs H)

/-- 仅用于有候选的纤维，待取迹的是依据早行及当前预选交计算的贪心关系。 -/
def ChoiceTrace (T : E → Fibre H K S) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  ∀ e a, (∃ v, (T e).candidate P.D a v) → ∀ b,
    Trace b (Pairs H ((greedy P.D P.p (T e) a).Reach H P.A))

theorem choose (B : Base H) (w : Sheet C T β) (tr : ChoiceTrace P T) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    ∃ d, Readable C d ∧ ∀ e, (∃ v, (T e).candidate P.D (β e) v) →
      Best (T e) P.D P.p.rank (β e) (d e) ∧
      ∀ n y, (greedy P.D P.p (T e) (β e)).Reach H P.A n y ↔ d e n = y := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨d,read,q⟩ := w.schedule B.names P.h P.p P.D P.adm
  refine ⟨d,read,fun e h => ?_⟩
  obtain ⟨r,_,_,best⟩ := q e h
  have u : Eval V {nat} old (d e) := read.read (g := fun _ => e) (n := id) (Term.const _) (.inl rfl)
  have l : Def V (up {nat} old) (fun z => (greedy P.D P.p (T e) (β e)).Reach H P.A z.1 z.2) :=
    u.congr fun z => (r _ _).symm
  obtain ⟨g,dom,eq⟩ := B.sequence _ l (tr e _ h) (fun n =>
    ⟨d e n,(r n _).mpr rfl,fun _ j => ((r n _).mp j).symm⟩)
  exact ⟨best ⟨g,dom,fun n y => (eq n y).trans (r n y)⟩,r⟩

theorem flags (run : P.Runs T β F)
    (eq : c.chosen = fun e => (P.event T β F e).selected)
    (frozen : ∀ e x, (T e).member x → (T e).name x = ⊥ ∨
      ∃ j t, P.slots.atSlot x j t ∧ (T e).name x = ↑t) :
    Flags c P.slots (P.event T β F) := by
  refine ⟨fun e x h => by rw [eq] at h; exact h,?_,fun _ _ _ l h => ⟨l,h⟩,
    fun _ _ h => frozen _ _ (c.subset _ _ h)⟩
  exact fun _ a prev u l => (run u a).mpr (prev u l)

theorem prepare (B : Base H) (w : Sheet C T β) (tr : ChoiceTrace P T) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (∀ e, (∃ a v, (T e).candidate P.D a v) → (T e).leastBad P.D (β e)) →
    c.chosen = Taken P.D P.p P.A T β F → ∃ d, Initial C c β P.D P.p d := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro low chosen
  obtain ⟨d,read,sel⟩ := choose P B w tr
  have bit := w.bit P.h P.D P.adm
  refine ⟨d,read,bit.congr ?_,?_⟩
  · intro e
    constructor
    · exact fun ⟨v,q⟩ => ⟨_,v,q⟩
    intro h
    obtain ⟨_,v,q,_⟩ := (low e h).1
    exact ⟨v,q⟩
  intro e h
  obtain ⟨_,v,q,_⟩ := (low e h).1
  obtain ⟨best,r⟩ := sel e ⟨v,q⟩
  refine ⟨low e h,best,fun n => ?_⟩
  rw [chosen]
  exact .inl ⟨n,(r n _).mpr rfl⟩

variable [LinearOrder S]

theorem replacement (B : Base H) (w : TableData C T) (tr : ChoiceTrace P T)
    (size : ∀ e x y, P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    ∀ e y, Taken P.D P.p P.A T β F e y → (T e).selected P.D y := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro e y hit
  have one (a) (r : Occurs P.D P.p P.A (T e) a y) : (T e).selected P.D y := by
    obtain ⟨v,q,_⟩ := hit_bad P.h P.p _ _ _ P.D r
    obtain ⟨d,_,opt⟩ := choose P B (Sheet.fixed (w.pool a)) tr
    obtain ⟨best,law⟩ := opt e ⟨v,q⟩
    obtain ⟨n,t⟩ := r
    rw [← (law n y).mp t]
    exact best.selected (size e) n
  exact hit.elim (one _) fun ⟨_,_,r⟩ => one _ r

def Senders (c : Carrier T) (β : E → Label H) (a : O H) : Prop :=
  ∀ u e, u < e → (∀ g, g < e → g ≤ u) → ∀ r, c.chosen u r →
    (T u).name r = ↑a → β e ≤ (T e).name r → (T e).name r < ↑a →
    ∃ z, c.chosen e z ∧ (T e).name z = (T e).name r ∧
      (T e).key r < (T e).key z ∧ (T e).size r < (T e).size z

theorem column (B : Base H) (w : TableData C T) (tr : ChoiceTrace P T)
    (size : ∀ e x y, P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y)
    (a : O H) (active : ∀ e, F a e)
    (change : ∀ u e, u < e → (∀ g, g < e → g ≤ u) → Shift (T u) (T e) ↑a)
    (send : Senders c β a) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    c.chosen = Taken P.D P.p P.A T β F → Nonempty (Local C c β P.D P.p a) := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro eq
  obtain ⟨d,read,opt⟩ := choose P B (Sheet.fixed (w.pool ↑a)) tr
  refine ⟨w.pool ↑a,d,read,fun e b => (opt e b).1,?_,change,?_⟩
  · intro e best n
    rw [eq]
    exact .inr ⟨a,active e,n,((opt e ⟨_,best.valid⟩).2 n _).mpr rfl⟩
  intro u e lt prev r m q b l
  obtain ⟨z,picked,rest⟩ := send u e lt prev r m q b l
  rw [eq] at picked
  exact ⟨z,replacement P B w tr size _ _ picked,rest⟩

#print axioms prepare
#print axioms column
end R5HighPay
