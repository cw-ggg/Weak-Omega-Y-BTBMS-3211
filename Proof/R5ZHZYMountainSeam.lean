import R5ZHZYMountainJoint
import R5ZHZYMountainCheck
import R5ZHZYCutChecks
/-! 在同一份可达普通输入上展示过低的壳与足够的切割。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYMountain.Check
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5ZFullPairRank (dst bare_rows)
open R5ZHZYCut.Check (input)
open OneY.Numeric OneY.Normalization
open R5TriProbe (R)

noncomputable def start := child (dst 0 false) 2

theorem input_eq : code start = input := by
  rw [start,R5PointAnchor.code,bare_rows]
  rw [R5ZFullPairRank.array,R4Validity.enc_node,show List.range 2 = [0,1] from rfl]
  simp only [List.map_cons,List.map_nil,line_code]
  rfl

theorem initial : Cover 1 short start := by
  have arr := bare_rows 0 2
  refine ⟨by decide,array_shape arr,array_size arr,?_⟩
  intro i r v p w a
  obtain ⟨lev,top⟩ := Small.initial (.inr rfl) w a
  have l := ((graph _ i).row r).parent_left a
  change v < 3 at w
  have u : i = 1 → r ≤ 0 := fun h => ((top h).1).le
  have one : Path (code start) (need short 1 i r v) 1 0 := array_pay arr (by decide) lev u _
  have two : Path (code start) (need short 1 i r v) 2 1 := array_pay arr (by decide) lev u _
  refine ⟨lev,?_⟩
  rcases (show v = 1 ∧ p = 0 ∨ v = 2 ∧ p = 1 ∨ v = 2 ∧ p = 0 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact one
  · exact two
  exact two.trans one
theorem failure (B : Cut) (w : (code B).columns.take 3 = R5ZHZYCut.Check.bad.columns) :
    ¬ Cover 1 (expand short 1) B := by
  intro g
  have a := (g.pay (by decide +kernel) survives.2.2.1).2
  unfold need at a
  rw [survives.2.2.2.1] at a
  have wrong := (stay a (by decide : 2 < 3)).2
  have e : TBMS.Native.Expr.ofColumns ((code B).columns.take 3) = R5ZHZYCut.Check.bad := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    rw [TBMSY.Band.list_columns,w]
  rw [e] at wrong
  exact R5ZHZYCut.Check.lost (R5ZHZYCut.route_iff.mp wrong)

theorem repair (n : ℕ) : ∃ B : Cut, R B < R start ∧ Cover 1 (expand short n) B := by
  apply initial.step Joint.local_cut
  exact step_iff_nonempty.mpr ⟨by decide,n,rfl⟩
end R5ZHZYMountain.Check
