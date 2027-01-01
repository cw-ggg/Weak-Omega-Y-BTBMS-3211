import R5ZLowEndpoint
import R5ZCheckRetier
import R5ZCheckCrossRows
import R5ZAdmission

/-! Independent reference maps for checking the published table. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Compare
open R5Translator
open R5Series.Figure (Data)
open BTBMS (Forest)
open R5ZCheck.Chunks (assemble Descending ValidY ValidB)

/-- Direct low conversion, high seed conversion and the compressed family. -/
def localMap : Translation := R5Low.run.merge (Scale.run.merge R5ZCheck.Retier.translation)

def heads := R5Global.Closure.atoms localMap

def byParts := R5ZCheck.Outer.translation heads

def reference := byParts.merge (localMap.merge unified)

theorem local_iff (s : List ℕ) (x : Forest) : localMap.toOrdinary s = some x ↔
    (EqualRank s x ∧ s ≤ Base.last) ∨ Scale.toOrdinary s = some x ∨ R5ZCheck.Retier.Pair s x := by
  rw [localMap,Translation.merge_iff,Translation.merge_iff,Base.interval]
  exact or_congr Iff.rfl (or_congr Iff.rfl (R5ZCheck.Retier.forward _ _))

theorem graph (s : List ℕ) (x : Forest) : reference.toOrdinary s = some x ↔
    R5ZCheck.Outer.Domain heads s x ∨ localMap.toOrdinary s = some x ∨ unified.toOrdinary s = some x := by
  rw [reference,Translation.merge_iff,Translation.merge_iff]
  exact or_congr (R5ZCheck.Outer.forward heads s x) Iff.rfl

theorem from_local {p : Data} (h : localMap.toOrdinary p.1 = some p.2) : Succeeds reference p :=
  R5Translator.success reference ((graph _ _).mpr (.inr (.inl h)))

theorem previous {p : Data} (h : Succeeds unified p) : Succeeds reference p :=
  R5Translator.success reference ((graph _ _).mpr (.inr (.inr h.1)))

theorem direct {s : List ℕ} {x : Forest} (h : R5Low.toWeak x = some s) :
    Succeeds reference (s,x) :=
  from_local ((Translation.merge_iff _ _ _ _).mpr (.inl (R5Low.inverse.mpr h)))

theorem seed_table (l : List Scale.Index) (h : Scale.admissible l = true) :
    Succeeds reference (Scale.render l) :=
  from_local ((local_iff _ _).mpr (.inr (.inl (Scale.pair l h).1)))

theorem blocks (ps : List Data) (h : ∀ p ∈ ps, R5Global.Atom p.1 ∧ localMap.toOrdinary p.1 = some p.2) :
    (ValidY (assemble ps).1 ↔ Descending ps) ∧
    (ValidB (assemble ps).2 ↔ Descending ps) ∧
    (Succeeds reference (assemble ps) ↔ Descending ps) := by
  have a : ∀ p ∈ ps, heads.Pair p := fun p m => (R5Global.Closure.atom_graph localMap).mpr (h p m)
  have b := R5ZCheck.Outer.principal heads a
  refine ⟨R5ZCheck.Chunks.y_iff b,R5ZCheck.Chunks.b_iff b,fun e => ?_,fun d => ?_⟩
  · exact (R5ZCheck.Chunks.rank_iff b).mp e.2.2
  · exact R5Translator.success reference ((graph _ _).mpr (.inl ⟨ps,a,d,rfl⟩))

theorem endpoint : Succeeds reference (Base.last,R5Low.C) :=
  from_local ((local_iff _ _).mpr (.inl ⟨Base.mark,le_rfl⟩))

theorem closedY (s : List ℕ) (l : s ≤ Base.last) :
    (∃ x, reference.toOrdinary s = some x) ↔ ValidY s := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,_,e,_⟩ := reference.sound h
    exact ⟨y,e⟩
  intro h
  obtain ⟨x,e⟩ := (Base.all_weak s).mpr ⟨h,l⟩
  exact ⟨x,(graph _ _).mpr (.inr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inl e))))⟩

theorem all_seeds (n : ℕ) : ∃ x, Succeeds reference ([1,n+2],x) := by
  by_cases e : n = 1
  · subst n
    exact ⟨R5TriProbe.L 0,from_local ((local_iff _ _).mpr (.inr (.inl (Scale.formula 0).1)))⟩
  obtain ⟨x,f⟩ := (Integration.seeds n).mpr e
  exact ⟨x,previous (R5Translator.success unified f)⟩

end R5Z.Compare
