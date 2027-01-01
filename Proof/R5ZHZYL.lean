import R5ZHZYLActual
/-! 有限命中的末步直接排除替换。低槽坐标不要求初切整条贪心列为旧图。 -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WChoose
open R5WLogic R5WFreeze R5WChanges R5ZHZYCover R5ZHZYCover.Price
variable {U K E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder K] [LinearOrder E] {C : Events V E} {n : ℕ}

theorem protect (S : Setup C H n K (O H)) {g : U} (run : S.run g)
    (sz : ∀ x y, S.p.rank x ≤ S.p.rank y → (S.raw S.first).size x ≤ (S.raw S.first).size y)
    (x : Old V) (pick : S.picked (view V g) S.first x) : Protected S.h (S.raw S.first) S.D x := by
  letI := numOrder H
  letI := numBot (H := H) S.h
  let Z := S.raw S.first
  have one (a) (h : S.hit Z a x) : Protected S.h Z S.D x := by
    obtain ⟨d,c,rfl⟩ := hit_bad S.h S.p Z a x S.D h
    intro y lt small bad
    rw [(c.2.1 ⊥).2] at bad
    obtain ⟨i,_,q,t⟩ := h
    apply small.not_ge
    apply sz
    rcases S.h.pred i with rfl|⟨j,rfl⟩
    · exact ((q _ _ t).1 rfl).2 y bad
    obtain ⟨_,_,step⟩ := (q _ _ t).2 j rfl
    exact step.2 y ⟨bad,lt.trans step.1.2⟩
  exact ((S.first_picked run x).mp pick).elim (one _) (fun ⟨_,_,hit⟩ => one _ hit)

variable {M : Bare.Ground V} {ℓ m b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} (X : Request M R decoder (R5WCrossJoin.query decoder extra) ℓ)
local notation "H₀" => M.toHeadData

def Chosen :=
  let T := X.closed
  let S := X.pre
  let u := X.u
  letI := numOrder H₀
  letI := numBot (H := H₀) S.h
  ∀ i, T.selected S.D (u i)

/-- 闭母只用逐项被选，开放母只用初切实际命中。 -/
theorem real_coordinates (chosen : Chosen X) :
    ∃ pi, Coordinates (M := M) X.audit pi := by
  obtain ⟨W,pay⟩ := Order.actual 1 X
  refine collapse X.audit X.letters X.gl X.pre.h X.active W pay X.raw_bound X.pre.D X.pre.adm ?_ ?_
  · rintro _ ⟨i,rfl⟩;exact chosen i
  apply protect X.pre X.run
  rw [X.mat.table]
  exact X.pre.p.sizeFirst

theorem paid (chosen : Chosen X) (s : Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) m b) :
    ∃ pi, Prices (M := M) X.audit s pi := by
  obtain ⟨pi,t⟩ := real_coordinates X chosen
  exact ⟨pi,prices_of_coordinate X.audit s t⟩

/-- 只从实付前缀提供物理数码，无需把带名低槽的比较作为输入。 -/
theorem digits (chosen : Chosen X)
    (bits : ∀ x : X.rows.Occ, Nonempty (Digits R H₀ m b x.val.1 (R.S x.val.2))) :
    ∃ (s : Quota (R := R) (Y := X.rows) (F := X.trim.alpha) (P := X.P) m b), ∃ pi,
      Prices (M := M) X.audit s pi := by
  have s := quota X.sound X.names X.top X.trim X.physical X.front.len bits
  exact ⟨s,paid X chosen s⟩
end R5ZHZYL
