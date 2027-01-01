import R5ZYLiftPositionReader
import R5ZCantorLiftBounds
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
namespace R5ZYLiftPosition
open R5Z.Cantor R5Z.Cantor.Queries Site LiftRun
open R5ZSiteRun (y headsY stagesY emptyY next_stage)
open R5ZHeadWF (yFace)
open R5ZZoneYRun (RealHead)

/-- 所有递归升层调用都直接落在最小头，最小头无后继调用。 -/
def Avoid (h : Weak.Word) :=
  yFace.dense h = some h ∧ yRun.stable h = false ∧
  (∀ p : Bool, h < block p.toNat) ∧
  ∀ q w, yRun.raise h = some (q,w) → ∀ v, yRun.Calls q w v → v = [4] ∧ h ≠ [4]

theorem low_head {h : Weak.Word} (a : RealHead h) (l : h ≤ R5ZSiteRun.nextY) : Avoid h := by
  have s : yFace.q.support h = [] := by
    rcases l.eq_or_lt with rfl|k
    · rfl
    obtain ⟨n,rfl⟩ := (headsY a).mpr k
    exact emptyY n
  refine ⟨Heads.weak_model.law.identity _ a _ (by rw [s];simp),?_,
    fun p => l.trans_lt (by cases p <;> decide),?_⟩
  · rcases l.eq_or_lt with rfl|k
    · decide +kernel
    obtain ⟨n,rfl⟩ := (headsY a).mpr k
    exact (stagesY n).1
  intro q w t v i
  rcases l.eq_or_lt with rfl|k
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans next_stage.1))
    rcases i with z|⟨d,j,o⟩
    · contradiction
    obtain rfl := List.mem_singleton.mp j
    exact ⟨List.mem_singleton.mp (show v ∈ [[4]] from o),by decide⟩
  obtain ⟨n,rfl⟩ := (headsY a).mpr k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans (stagesY n).2.1))
  rcases i with z|⟨d,j,o⟩
  · contradiction
  obtain ⟨e,rfl⟩ := List.mem_replicate.mp j
  exact ⟨List.mem_singleton.mp (show v ∈ [[4]] from o),by simp [y,e]⟩

theorem low (x : Y.point) (k : Y.raw x < R5ZSiteRun.Plus.endY) :
    Avoid [4] ∧ ∀ z ∈ leaves (Codec.words.read (Y.raw x)).term,
      ∀ d ∈ Queries.weak.blocks z, ∀ h ∈ (ySite.tree d).heads, Avoid h := by
  refine ⟨low_head (R5ZSiteRun.realY 0) (by decide),?_⟩
  intro z m d i h j
  have c := (R5ZSiteRun.Plus.left x).mpr k z m d i
  exact low_head (weak_source.real d c.1 h j) (c.2 h j)

theorem low_run {x : Weak.Word} (k : x < R5ZSiteRun.Plus.endY) (r s : Heads.Forward) :
    Heads.fromY (toB r) x = R5Low.run.toOrdinary x ∧
    Heads.fromY (toB r) x = Heads.fromY (toB s) x := by
  have e (t : Heads.Forward) : Heads.fromY (toB t) x = R5Low.run.toOrdinary x :=
    Option.ext fun _ => same_as_low t k
  exact ⟨e r,(e r).trans (e s).symm⟩
end R5ZYLiftPosition
