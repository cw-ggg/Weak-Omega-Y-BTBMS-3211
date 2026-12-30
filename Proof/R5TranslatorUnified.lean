import R5TranslatorReach

/-! 统一入口。把非增指标序列的译码器用于跨层递归的每一个底项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Translator
open R5Series.Figure (Data raw)
open OmegaY.PTO (rho Before)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
open BTBMS (Forest)
variable {p : Data} {s : List ℕ} {x : Forest} {K : ℕ}

def unified := R5Global.Layers.ELimit.Global.run Integration.source

theorem unified_graph (s : List ℕ) (x : Forest) : unified.toOrdinary s = some x ↔
    R5Global.Layers.ELimit.Global.Domain Integration.source (s,x) := R5Global.Layers.ELimit.Global.graph _ _ _

theorem unified_inverse (s : List ℕ) (x : Forest) : unified.toOrdinary s = some x ↔
    unified.toWeak x = some s := unified.inverse s x

theorem unified_translated (h : unified.toOrdinary s = some x) :
    ∃ y : GeneratedExpr, ∃ z : Cut, y.val.val = s ∧ z.val.val = x ∧ rho y = R z ∧
      ∀ i : Before ≃r below, i y = z ∧ i.symm z = y := unified.translated _ _ h

namespace Integration
open R5Global.Layers.ELimit.Global

theorem limits (h : R5Global.Layers.ELimit.Global.sums.toOrdinary p.1 = some p.2) : Succeeds unified p := by
  apply R5Global.Layers.ELimit.Global.pair
  exact expand local_base ((R5Global.Layers.ELimit.Global.graph _ _ _).mp h)

theorem algebra_ok (h : algebra.toOrdinary p.1 = some p.2) : Succeeds unified p := by
  apply R5Global.Layers.ELimit.Global.pair
  exact expand previous (algebraic ((algebra_graph _ _).mp h))

theorem arches_ok (h : arches.toOrdinary p.1 = some p.2) : Succeeds unified p := by
  apply R5Global.Layers.ELimit.Global.pair
  apply R5Global.Layers.ELimit.Global.power
  apply R5Global.Layers.ELimit.Global.base
  exact (Translation.merge_iff _ _ _ _).mpr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inl h)))

theorem cycles_ok (h : cycles.toOrdinary p.1 = some p.2) : Succeeds unified p :=
  arches_ok (R5Series.Figure.Gate.Arch.extends_cycles h).1

theorem epsilon (h : R5Global.Layers.Eps.Global.sums.toOrdinary p.1 = some p.2) : Succeeds unified p :=
  limits (R5Global.Layers.ELimit.Global.old (p:=p) h).1

theorem retains (h : extended.toOrdinary p.1 = some p.2) : Succeeds unified p :=
  algebra_ok (R5Translator.previous h).1

theorem initial {a : GeneratedExpr} {b : Cut} (w : R5Global.Power.Window K a.val.val)
    (h : rho a = R b) (l : R5Global.Exponents.index a < R5Global.Layers.ELimit.roof 1) :
    Succeeds unified (raw a b) :=
  limits (R5Global.Layers.ELimit.Global.success w h (R5Global.Layers.ELimit.Global.initial K _ l)).1

theorem strict (K j n : ℕ) :
    let q := R5Series.Figure.All.sample (R5Series.Figure.seed K (j+1)) n
    Succeeds unified q ∧ extended.toOrdinary q.1 = none ∧ extended.toWeak q.2 = none ∧
      R5Global.Power.sums.toOrdinary q.1 = none ∧ R5Global.Power.sums.toWeak q.2 = none := by
  obtain ⟨_,t,u⟩ := double_extra K j n
  exact ⟨algebra_ok t.1,u⟩

def MissingY (s : List ℕ) := Left s ∧ source.toOrdinary s = none
def MissingB (x : Forest) := Right x ∧ source.toWeak x = none

instance (s : List ℕ) : Decidable (MissingY s) := by unfold MissingY;infer_instance
instance (x : Forest) : Decidable (MissingB x) := by unfold MissingB;infer_instance

theorem same {a : GeneratedExpr} {b : Cut} (e : rho a = R b) :
    MissingY a.val.val ↔ MissingB b.val.val := by
  have h : EqualRank a.val.val b.val.val := ⟨_,_,rfl,rfl,e⟩
  rw [MissingY, MissingB, agree e]
  apply and_congr_right;intro _
  constructor
  · intro u;exact (missing source (p:=(a.val.val,b.val.val)) h (by rw [u];simp)).2
  intro u;exact (missing source (p:=(a.val.val,b.val.val)) h (by intro v;have t := (source.inverse _ _).mp v;change source.toWeak b.val.val = some a.val.val at t;rw [u] at t;contradiction)).1

theorem total : R5Global.Total unified ↔ ∀ a : GeneratedExpr, ¬ MissingY a.val.val := by
  rw [unified,R5Global.Layers.ELimit.Global.total]
  exact forall_congr' fun a => by simp only [MissingY,not_and,Option.ne_none_iff_exists']

theorem totalB : R5Global.Total unified ↔ ∀ b : Cut, ¬ MissingB b.val.val := by
  rw [unified,R5Global.Layers.ELimit.Global.totalB]
  exact forall_congr' fun b => by simp only [MissingB,not_and,Option.ne_none_iff_exists']

end Integration
end R5Translator
