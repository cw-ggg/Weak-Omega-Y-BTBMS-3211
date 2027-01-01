import R5ZHZYScrRows

/-! 上游已有完整预执行时，直接取它的原始付价出现。这里单列强模型下的特例，
不将其用作弱模型已具有预执行的论据。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYScr
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5ZHZYCover R5WRegister R5WLogic R5WReselect
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (1+1) V} {A : Raw (Tests V)}
  {Q : R5WHistory.Extra 1} {m b : ℕ} (X : Request M R decoder Q A)
  (ok : ∀ j, (screen m b).pass (Tests V) (X.d j))

theorem in_range (o : X.rows.Occ) : o.val.2 < R5WKeys.lengthAt R M.toHeadData o.val.1 := by
  have t := (R5WChart.trim_iff (R5WFreeze.rows R X.names) X.pre (execute M X.pre).choose _ _).mp o.property
  exact (R5WKeys.num_order X.names _ _ R.less).mp t.2.2

include ok

theorem actual (o : X.rows.Occ) : Nonempty (Price.Digits R M.toHeadData m b o.val.1 (R.S o.val.2)) :=
  paid (R5WKeys.barePhysical R X.names) (execute M X.pre).choose_spec.1 X.src X.pool ok X.mat
    (X.picked o) (in_range X o)

theorem actual_quota : Price.Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) m b :=
  Price.quota X.sound X.names X.top X.trim X.physical (in_range X) (actual X ok)

theorem actual_shape (o : X.rows.Occ) :
    Nonempty (Price.Shape m b (X.trim.alpha.cap 1) (X.trim.alpha.cap 0) (X.audit.full o)) :=
  ⟨Price.shapes X.audit (actual_quota X ok) o⟩
end
end R5ZHZYScr
