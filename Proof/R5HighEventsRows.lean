import R5HighEventsFibre
import R5HighBodyPrior

/-! 每行的早保留和预选交都是统一旧式。零行在零时刻使用与后切相同的两种位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighEvents
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj ordObj)
open HeadClock.OldDef.Hist (cons)
open R5HighAux.Old R5HighCuts R5WDescent R5WChoose
open OneY.PairPTO.ACA.Second
open R5HighBody (bit chosen flag everyPrior prior_iff)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {Key Size : Type}

structure TestsAt (K r : ℕ) where
  seed : Code K r
  hit : Code K r
  short : Code K r

structure Plan (K n : ℕ) where
  start : Code K 1
  active : Tables K (n+6)
  test : ∀ i : Fin (n+6), i.val ≠ 0 → Code K (i.val+1) → TestsAt K (i.val+1)

namespace Plan
variable (p : Plan K n)

def pool (i : Fin (n+6)) := everyPrior i p.active true

def fields (i : Fin (n+6)) (h : i.val ≠ 0) : R5HighBody.Fields K (i.val+1) :=
  let t := p.test i h (p.pool i)
  ⟨p.active i,everyPrior i p.active false,t.seed,t.hit,t.short⟩

def rows : R5HighBody.Rows K n := fun i h => (p.fields i h).atoms

def bodies := R5HighBody.bodies p.start p.rows

structure Matches (A : History G) (z : Obj B) : Prop where
  sol : Solves p.bodies.tables z A.table
  onStage : ∀ i t, (p.active i).eval (earlier A.table i t) (R5HighBody.base t z) ↔ G.Valid (toLex (i,t))
  flags : ∀ a, A.table 0 (toLex fun _ => zero B.H) (flag B a) ↔ A.start.kept a
  members : ∀ x, A.table 0 (toLex fun _ => zero B.H) (chosen B x) ↔ A.start.selected x

namespace Matches
variable {p} {A : History G} {z : Obj B} (m : p.Matches A z)
include m

theorem detectable {S : Obj B → Oracle K (n+6) B} (st : Stored B S) (eq : A.table = S z) :
    G.Detectable := by
  intro X Γ i t l
  obtain ⟨q,h⟩ := removeMask i (p.active i) Fin.val
  refine (q.bounded st (v:=fun x => R5HighBody.base (t x) z) (z:=fun _ => z) ?_ (Term.const _)).congr ?_
  · intro k
    unfold R5HighBody.base inputs
    split_ifs
    · exact l _
    all_goals exact Term.const _
  intro x
  rw [← eq]
  refine (h _ _ (t x) ?_).trans (m.onStage i _)
  funext j
  simp only [comp_apply,R5HighBody.base,inputs,dif_pos j.isLt]

theorem marks (a : O B.H) (e : G.E) :
    A.table (ofLex e.val).1 (ofLex e.val).2 (flag B a) ↔ A.marks a e := by
  unfold History.marks
  split
  · next h => rw [(Grid.first_iff e).mp h]; exact m.flags a
  rfl

theorem selected (x : Obj B) (e : G.E) :
    A.table (ofLex e.val).1 (ofLex e.val).2 (chosen B x) ↔ A.pick e x := by
  unfold History.pick
  split
  · next h => rw [(Grid.first_iff e).mp h]; exact m.members x
  rfl

theorem past (e : G.E) (a : O B.H) :
    (everyPrior (ofLex e.val).1 p.active false).eval
      (earlier A.table (ofLex e.val).1 (ofLex e.val).2)
      (cons (ordObj B a) (R5HighBody.base (ofLex e.val).2 z)) ↔ ∀ u, u < e → A.marks a u := by
  refine (prior_iff (valid:=G.Valid) _ _ _ _ _ _ _ (fun k t _ => m.onStage k t)).trans ?_
  rw [Prod.mk.eta,toLex_ofLex]
  exact forall_congr' fun u => forall_congr' fun _ => m.marks a u

theorem pool (e : G.E) (x : Obj B) :
    (p.pool (ofLex e.val).1).eval (earlier A.table (ofLex e.val).1 (ofLex e.val).2)
      (cons x (R5HighBody.base (ofLex e.val).2 z)) ↔ A.pool e x := by
  refine (prior_iff (valid:=G.Valid) _ _ _ _ _ _ _ (fun k t _ => m.onStage k t)).trans ?_
  rw [Prod.mk.eta,toLex_ofLex]
  exact forall_congr' fun u => forall_congr' fun _ => m.selected x u

theorem inactive {i : Fin (n+6)} (h : i.val ≠ 0) (t : Time K B)
    (l : ¬ G.Valid (toLex (i,t))) (x : Obj B) : ¬ A.table i t x :=
  R5HighBody.solves_inactive (start:=p.start) (R:=p.rows) m.sol h (mt (m.onStage i t).mp l) x

variable [Zero (Num B.V)] [LinearOrder Key]
    {W : Physical G Key Size} {I : Inputs B.H} {β : G.E → Label B.H}

theorem program (first : I.event (W.fibres A) β A.marks G.first = A.start)
    (tests : ∀ e : G.E, ∀ h : (ofLex e.val).1.val ≠ 0,
      let i := (ofLex e.val).1
      let t := (ofLex e.val).2
      let J := earlier A.table i t
      let u := R5HighBody.base t z
      let r := p.test i h (p.pool i)
      (∀ x, (p.pool i).eval J (cons x u) ↔ (W.fibres A e).member x) →
      (∀ x, r.seed.eval J (cons x u) ↔ I.hit (W.fibres A e) (β e) x) ∧
      (∀ a x, r.hit.eval J (cons (ordObj B a) (cons x u)) ↔ I.hit (W.fibres A e) ↑a x) ∧
      (∀ a x, r.short.eval J (cons (ordObj B a) (cons x u)) ↔
        (W.fibres A e).name x < ↑a ∧ ∀ j b, I.slots.atSlot x j b → b < a)) :
    W.Program A I β z p.rows p.start := by
  refine ⟨m.sol,first,?_⟩
  intro e h
  have l := ((G.bounds e).1).lt_of_ne fun eq => h ((Grid.first_iff e).mpr eq.symm)
  obtain ⟨a,b,c⟩ := tests e h (fun x => (m.pool e x).trans (W.later A _ ⟨⟨_,l⟩⟩ x).symm)
  exact (p.fields _ h).event I _ _ _ _ ((m.onStage _ _).mpr (by
    rw [Prod.mk.eta,toLex_ofLex]; exact e.property)) (m.past e) a b c

end Matches
end Plan
end
end R5HighEvents
