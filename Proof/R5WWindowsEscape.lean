import R5WWindowsFirst

set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WWindows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WSample R5WArrivals R5WChart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}
  {p : Num V → Set.Iio t} {Q : Num V → Old V → Prop}

/-- 任一命中任意晚的实际行的旧族中，均有旧子族不断严格增长，
且同时避开给定的有限组外层可读递增列。 -/
def Escape (H : HeadData V) (d : Num V → Old V) :=
  ∀ w, Often H d w →
    (∀ ds : List (Stream H), ∃ z, Sub z w ∧ Rising z ∧ ¬ Meets ds z) ∧
    ∀ D : Batch H, ∃ z, Sub z w ∧ Rising z ∧ ¬ D.hits z

def Barrier (P : Setup (events F D) M.toHeadData n K S) (g : U) (t : Event F) :=
  (t = middle F ∨ (∃ x, t = paid F x false) ∨ t = last F) ∧
  Nonempty (Set.Iio t) ∧ (∀ i, i < t → ∃ l, i < l ∧ l < t) ∧
  ¬ Wide M.toHeadData (events F D) t ∧ (∀ i, i < t → SeenAt P g i) ∧
  ∃ b, ¬ Window b (P.actual (view V g) t).member ∧
    ∀ p : Num V → Set.Iio t, (letI := numOrder M.toHeadData; Monotone p) →
    ReadableAt D p → Cofinal M.toHeadData p →
    ∃ (d : Stream M.toHeadData) (u : Old V), Losses b (Bit P g p) d.seq ∧
      (∀ i, Mem (part V) (d.seq i) u) ∧ Escape M.toHeadData d.seq

theorem barrier (run : P.run g) (prev : ∀ i, i < t → SeenAt P g i)
    (fail : ¬ LimitAt P g t) : Barrier P g t := by
  letI := numOrder M.toHeadData
  unfold LimitAt at fail
  push Not at fail
  obtain ⟨ne,many,small,b,no⟩ := fail
  refine ⟨limit_cases P.h t ne many,ne,many,small,prev,b,no,?_⟩
  intro p mono read cof
  obtain ⟨d,u,e,f,r,m⟩ := rows P.names (bit_def P g read)
    (fun i j l y => prior_pick M P run (mono l) y) b (fun i => prev _ (p i).property b)
  refine ⟨⟨d,f,r⟩,u,e,m,?_⟩
  intro w often
  have bad : ¬ MinimalOnSets (Split b w) := fun wf =>
    no (lift_loss run ne cof e (recover P.names f r b w often wf))
  refine ⟨fun ds => ?_,obstruction_internal P.names P.h bad⟩
  obtain ⟨z,a,q,out⟩ := obstruction bad ds
  exact ⟨z,a,q,fun ⟨d,h,i,t⟩ => out d h i t⟩

theorem escape {T : Setup (events F D) M.toHeadData n K S}
    (run : P.run g) (run' : T.run g) (same : P.picked (view V g) = T.picked (view V g))
    (agree : ∀ t y, (P.actual (view V g) t).member y ↔ (T.actual (view V g) t).member y)
    (frozen : T.Frozen (view V g)) (stock : Test M.toHeadData {old} (T.raw T.first).member)
    (inputs : ∀ t, Inputs M T t) (fail : ¬ Windows P g) : ∃ t, Barrier P g t := by
  by_contra no
  refine fail (using_limits run' same agree frozen stock inputs ?_).1
  intro t prev
  exact Classical.byContradiction fun h => no ⟨t,barrier run prev h⟩
end R5WWindows
