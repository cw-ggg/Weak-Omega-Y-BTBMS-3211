import R5HighEventsHistory
import R5WFreezeRows

/-! 预选交只查以前的实选位。重读固定记录及其冻结名从同一个物理游标开始。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5HighEvents
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old R5HighCuts R5WDescent R5WChoose OneY.PairPTO.ACA
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {Key Size : Type}

structure Physical (G : Grid K n B) (Key Size : Type) [Zero (Num B.V)] where
  R : letI := numOrder B.H; RawModel (Tests B.V)
  init : Obj B → Prop
  key : Obj B → Num B.V → Key
  size : Obj B → Size
  L : Tariff G
  len : letI := numOrder B.H
    ∀ x, L.len x = R5WInternal.len R (R5WBranches.head R (R5WFreeze.address R B.H x))

namespace Physical
variable [Zero (Num B.V)] (W : Physical G Key Size) (A : History G)

def input (e : G.E) (x : Obj B) :=
  if (ofLex e.val).1.val = 0 then W.init x else A.pool e x

def fibres (e : G.E) : Fibre B.H Key Size :=
  letI := numOrder B.H
  ⟨W.input A e,fun x => R5WFreeze.label W.R B.H x (W.L.point e x),
    fun x => W.key x (W.L.point e x),W.size⟩

theorem later (e : G.E) (ne : Nonempty (Set.Iio e)) (x : Obj B) :
    (W.fibres A e).member x ↔ A.pool e x := by
  obtain ⟨⟨u,l⟩⟩ := ne
  have h := (G.bounds u).1.trans_lt l
  exact iff_of_eq (if_neg (mt (Grid.first_iff e).mp h.ne'))

theorem anchored {u e : G.E} (l : u < e) {x : Obj B} (h : (W.fibres A e).member x) :
    A.start.selected x := A.base ((G.bounds u).1.trans_lt l) x ((W.later A e ⟨⟨u,l⟩⟩ _).mp h)

theorem frozen {P : Inputs B.H} (names : BareRun.Named B.H)
    (slots : letI := numOrder B.H; P.slots = R5WFreeze.slots W.R names)
    (e : G.E) (x : Obj B) (_ : (W.fibres A e).member x) :
    (W.fibres A e).name x = ⊥ ∨
      ∃ j t, P.slots.atSlot x j t ∧ (W.fibres A e).name x = ↑t := by
  letI := numOrder B.H
  rw [slots]
  exact R5WFreeze.support W.R x (W.L.point e x)

theorem spent (e : G.E) (x : Obj B) (l : W.L.point e x = W.L.len x) :
    (W.fibres A e).name x = ⊥ := by
  letI := numOrder B.H
  apply R5WFreeze.last_label W.R
  intro z f h
  rw [l,W.len,R5WFreeze.address_eq W.R h]

theorem same (u e : G.E) (x : Obj B) (l : W.L.point u x = W.L.point e x) :
    (W.fibres A u).name x = (W.fibres A e).name x ∧ (W.fibres A u).key x = (W.fibres A e).key x := by
  letI := numOrder B.H
  exact ⟨congrArg (R5WFreeze.label W.R B.H x) l,congrArg (W.key x) l⟩

variable [LinearOrder Key]

structure Program (P : Inputs B.H) (β : G.E → Label B.H) (z : Obj B)
    (R : R5HighBody.Rows K n) (start : Code K 1) : Prop where
  sol : Solves (R5HighBody.bodies start R).tables z A.table
  initial : P.event (W.fibres A) β A.marks G.first = A.start
  check : ∀ e : G.E, ∀ h : (ofLex e.val).1.val ≠ 0,
    (R (ofLex e.val).1 h).Matches (earlier A.table (ofLex e.val).1 (ofLex e.val).2)
      (ofLex e.val).2 z (P.event (W.fibres A) β A.marks e)

namespace Program
variable {W A} {P : Inputs B.H} {β : G.E → Label B.H} {z : Obj B}
    {R : R5HighBody.Rows K n} {start : Code K 1} (q : W.Program A P β z R start)
include q

theorem runs : P.Runs (W.fibres A) β A.marks := by
  intro e a
  conv_lhs => unfold History.marks
  split
  · next h => rw [(Grid.first_iff e).mp h,q.initial]
  exact R5HighBody.solves_flag q.sol (q.check _ ‹_›) a

theorem selected (e : G.E) (x : Obj B) :
    A.pick e x ↔ (P.event (W.fibres A) β A.marks e).selected x := by
  unfold History.pick
  split
  · next h => rw [(Grid.first_iff e).mp h,q.initial]
  exact R5HighBody.solves_chosen q.sol (q.check _ ‹_›) x

theorem inter (e : G.E) (ne : Nonempty (Set.Iio e)) (x : Obj B) :
    (W.fibres A e).member x ↔ ∀ u, u < e → (P.event (W.fibres A) β A.marks u).selected x :=
  (W.later A e ne x).trans (forall_congr' fun u => forall_congr' fun _ => q.selected u x)

variable (D : G.Detectable) {T : Obj B → Oracle K (n+6) B}

theorem small (names : BareRun.Named B.H) (st : Stored B T) (eq : A.table = T z)
    (data : TableData D.events (W.fibres A)) (sheet : Sheet D.events (W.fibres A) β) :
    Def B.V (up {D.events.code} mark) (fun y => A.marks y.2 y.1) := by
  apply A.small D st eq
  have r := P.readable (F:=fun _ _ => False) names data sheet
    (Def.constProp B.H.height False)
  rw [← q.initial,P.past (G:=fun _ _ => False) (fun _ u h => ((G.bounds u).1.not_gt h).elim)]
  refine r.kept_def (π:=fun _ => G.first) ?_ id (.inl rfl)
  rintro _ (rfl : _ = D.events.code)
  exact Term.const _

theorem assemble (names : BareRun.Named B.H) (st : Stored B T) (eq : A.table = T z)
    (data : TableData D.events (W.fibres A)) (sheet : Sheet D.events (W.fibres A) β)
    (slots : letI := numOrder B.H; P.slots = R5WFreeze.slots W.R names) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    (∀ e, (∃ a v, (W.fibres A e).candidate P.D a v) → (W.fibres A e).leastBad P.D (β e)) →
    ∃ (c : Carrier (W.fibres A)) (r : Register D.events c P.slots β), r.kept = A.marks ∧
      c.chosen = A.pick ∧ c.chosen = fun e => (P.event (W.fibres A) β A.marks e).selected := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  intro least
  obtain ⟨c,r,l,_,p⟩ := P.assemble q.runs (q.small D names st eq data sheet) q.inter
    (W.frozen A names slots) least
  exact ⟨c,r,l,p.trans (funext fun e => funext fun x => propext (q.selected e x).symm),p⟩

end Program
end Physical
end
end R5HighEvents
