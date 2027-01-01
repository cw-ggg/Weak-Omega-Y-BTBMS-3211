import R5ZFrontBoundCalls
import R5ZCantorLiftFrontierUnion

/-! 严格初段上的本侧归纳。只有层数谓词对有限换名封闭。 -/
namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open R5ZTipDepth (Crown crownY crownB)
open R5ZTipDescent (Keeps all_calls)
open Named (Books)
open Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 2300000
variable {X Z : Type} [LinearOrder X] [LinearOrder Z]
  {A : LiftRun X} {F : Face X} {N : Names X} {S U P : X → Prop}
  {h : Option X} {x : X} {b : Books X X} {w : List X} {n : ℕ}

def Cut (A : LiftRun X) (F : Face X) (U : X → Prop) : Option X → Prop
  | none => ∀ z, A.Level F 0 z → U z
  | some k => Frontier.First (A.Level F 0) U k

def J (F : Face X) (h : Option X) (x : X) := F.Fin x ∧ ∀ k ∈ h, x < k

def names (F : Face X) (h : Option X) (b : Books X X) :=
  b.old ++ h.toList.flatMap F.q.support

structure PriorCalls (A : LiftRun X) (F : Face X) (h : Option X) (P : X → Prop)
    (b : Books X X) (w : List X) : Prop where
  raw : ∀ z, A.Calls b w z → J F h z ∧ P z
  actual : ∀ f, Fresh F (names F h b) f → ∀ z, Occurs A w z →
    ∃ y, F.rename (restore F b f) z = some y ∧ J F h y ∧ P y

def Step (A : LiftRun X) (F : Face X) (h : Option X) (P : X → Prop) :=
  ∀ x, J F h x → A.stable x = false → ∀ b w, A.raise x = some (b,w) →
    PriorCalls A F h P b w → P x

theorem Cut.live (c : Cut A F U h) {k : X} (i : k ∈ h) : A.Level F 0 k := by
  cases h with
  | none => contradiction
  | some t =>
    have eq : t = k := Option.some.inj i
    subst k
    exact (show Frontier.First (A.Level F 0) U t from c).live

theorem Cut.previous (c : Cut A F U h) (j : J F h x) (s : A.stable x = true) : U x := by
  have v := level_zero.mpr ⟨j.1,s⟩
  cases h with
  | none => exact (show ∀ z, A.Level F 0 z → U z from c) x v
  | some t => exact (show Frontier.First (A.Level F 0) U t from c).earlier x v (j.2 _ rfl)

variable (a : Rules A F N S) (tree : RenameTree A F N S) (bottom : ∀ z, ¬ z < A.site.empty)
  (keep : Keeps A F) (crown : Crown A F.Fin)
include a tree bottom keep crown

/-- 两类调用都留在本侧的严格初段且早一层。高头本身仍以真实旧号为参数。 -/
theorem prior (c : Cut A F U h) (j : J F h x) (l : A.Level F (n+1) x)
    (e : A.raise x = some (b,w)) : PriorCalls A F h (A.Level F n) b w := by
  have p := a.piece l e
  constructor
  · intro z m
    have g := p.prior z m
    refine ⟨⟨g.fin,?_⟩,g⟩
    intro k i
    obtain ⟨v,s⟩ := level_zero.mp (c.live i)
    exact all_calls keep crown v s j.1 (j.2 _ i) e _ m
  intro f r z m
  have t : Fresh F b.old f := r.sub (by intro _ i;exact List.mem_append_left _ i)
  obtain ⟨y,g,v⟩ := restored a p t m
  refine ⟨_,g,⟨v.fin,?_⟩,v⟩
  intro k i
  obtain ⟨q,s⟩ := level_zero.mp (c.live i)
  have u : Fresh F (b.old ++ F.q.support k) f := by
    change h = some k at i
    simpa [names,i] using r
  exact below a p t ((bound a tree bottom j.1 q s e u).mp (j.2 _ i)) m g

theorem induct (c : Cut A F U h) (base : ∀ z, U z → P z) (step : Step A F h P)
    (x : X) (j : J F h x) : P x := by
  obtain ⟨n,l⟩ := (a.declines.levels x).mp j.1
  induction n generalizing x with
  | zero => exact base _ (c.previous j (level_zero.mp l).2)
  | succ n ih =>
    cases s : A.stable x with
    | true => exact base _ (c.previous j s)
    | false =>
      obtain ⟨b,w,e⟩ := a.declines.raise _ j.1 s
      have t := prior a tree bottom keep crown c j l e
      apply step _ j s b w e
      constructor
      · intro z i
        obtain ⟨u,g⟩ := t.raw z i
        exact ⟨u,ih _ u g⟩
      intro f r z i
      obtain ⟨y,m,u,g⟩ := t.actual f r z i
      exact ⟨_,m,u,ih _ u g⟩

omit a tree bottom keep crown in
theorem inductY {U P : Word → Prop} {h : Option Word} (c : Cut yRun yFace U h)
    (base : ∀ z, U z → P z) (step : Step yRun yFace h P) (x : Word) (j : J yFace h x) : P x :=
  induct rulesY R5ZLiftJointY.renameTree (fun _ => List.not_lt_nil _)
    R5ZTipDescent.weak crownY c base step x j

omit a tree bottom keep crown in
theorem inductB {U P : Forest → Prop} {h : Option Forest} (c : Cut bRun bFace U h)
    (base : ∀ z, U z → P z) (step : Step bRun bFace h P) (x : Forest) (j : J bFace h x) : P x :=
  induct rulesB R5ZLiftJointBT.renameTree (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    R5ZTipDescent.ordinary crownB c base step x j
end R5ZFrontBound
