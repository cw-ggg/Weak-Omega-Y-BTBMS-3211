import R5WHistoryStack

/-! Conditions at an actual occurrence, with all columns on its visible stack.
Stored parent numbers are successors. Query targets are unshifted. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WHistory
open R5WInternal R5WCode OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h l b : Raw.Func}

def unitCol := R.S (R.pair R.zero (R.pair R.one R.zero))
def blank (x t : N) := args R x t R.zero R.zero
def once (x t : N) := args R x t (unitCol R) R.one

def Parent (c k p : N) := k < len R c ∧ R.left (get R c k) = R.S p

def Ancestor (x t c p : N) := ∃ y < t, Parent R c R.zero y ∧ Reaches R (blank R x t) y p

def Prior (x t r p : N) := ∃ y < r, reply R (once R x t) r = R.S y ∧ Reaches R (once R x t) y p

def ConditionA (x t c k p : N) :=
  let a := args R x t c k
  Correct R a t ∧ ∃ y < t, Reaches R a y p ∧
    ((k = R.zero ∧ t = R.S y) ∨ ∃ j < k, k = R.S j ∧ Parent R c j y)

def Support (x t c k p : N) :=
  (R.zero < k ∨ R.right (get R c R.zero) ≠ R.zero → Prior R x t t p) ∧
  ∀ r < t, Ancestor R x t c r → p < r → Prior R x t r p

def CheckRow (x t c : N) :=
  Correct R (blank R x t) t ∧ Correct R (once R x t) t ∧
  ∀ k < len R c, ∃ p < t, Parent R c k p ∧ ConditionA R x t c k p ∧
    Ancestor R x t c p ∧ Support R x t c k p

theorem args_pr (x : Raw.PR f) (t : Raw.PR g) (c : Raw.PR h) (k : Raw.PR l) :
    Raw.PR (fun A z => args A (f A z) (g A z) (h A z) (l A z)) := (x.pair t).pair (c.pair k)

theorem blank_pr (x : Raw.PR f) (t : Raw.PR g) : Raw.PR (fun A z => blank A (f A z) (g A z)) :=
  args_pr x t Raw.PR.zero Raw.PR.zero

theorem once_pr (x : Raw.PR f) (t : Raw.PR g) : Raw.PR (fun A z => once A (f A z) (g A z)) :=
  args_pr x t (Raw.PR.zero.pair (Raw.PR.zero.succ.pair Raw.PR.zero)).succ Raw.PR.zero.succ

theorem parent_pr (c : Raw.PR f) (k : Raw.PR g) (p : Raw.PR h) :
    Raw.PRPred (fun A z => Parent A (f A z) (g A z) (h A z)) :=
  (k.lt (len_pr c)).and ((get_pr c k).left.eq p.succ)

theorem ancestor_pr (x : Raw.PR f) (t : Raw.PR g) (c : Raw.PR h) (p : Raw.PR l) :
    Raw.PRPred (fun A z => Ancestor A (f A z) (g A z) (h A z) (l A z)) := by
  have i := Raw.PR.id.left
  have y := Raw.PR.id.right
  refine (((parent_pr (c.comp i) Raw.PR.zero y).and
    (reaches_pr ((blank_pr x t).comp i) y (p.comp i))).exBound t).of_iff ?_
  intro M _ _ V A z
  simp only [Ancestor,A.left_pair,A.right_pair]

theorem prior_pr (x : Raw.PR f) (t : Raw.PR g) (r : Raw.PR h) (p : Raw.PR l) :
    Raw.PRPred (fun A z => Prior A (f A z) (g A z) (h A z) (l A z)) := by
  have i := Raw.PR.id.left
  have y := Raw.PR.id.right
  have a := once_pr x t
  refine ((((respond_pr.comp (a.pair r)).comp i).eq y.succ).and
    (reaches_pr (a.comp i) y (p.comp i)) |>.exBound r).of_iff ?_
  intro M _ _ V A z
  simp only [Prior,reply,A.left_pair,A.right_pair]

theorem condition_pr (x : Raw.PR f) (t : Raw.PR g) (c : Raw.PR h) (k : Raw.PR l) (p : Raw.PR b) :
    Raw.PRPred (fun A z => ConditionA A (f A z) (g A z) (h A z) (l A z) (b A z)) := by
  have i := Raw.PR.id.left
  have y := Raw.PR.id.right
  have a := args_pr x t c k
  have prev := (((k.comp i.left).eq y.succ).and (parent_pr (c.comp i.left) y i.right)).exBound (k.comp i)
  have start := ((k.comp i).eq Raw.PR.zero).and ((t.comp i).eq y.succ)
  have e := ((reaches_pr (a.comp i) y (p.comp i)).and (start.or prev)).exBound t
  refine ((correct_pr a t).and e).of_iff ?_
  intro M _ _ V A z
  simp only [ConditionA,A.left_pair,A.right_pair]

theorem support_pr (x : Raw.PR f) (t : Raw.PR g) (c : Raw.PR h) (k : Raw.PR l) (p : Raw.PR b) :
    Raw.PRPred (fun A z => Support A (f A z) (g A z) (h A z) (l A z) (b A z)) := by
  have i := Raw.PR.id.left
  have y := Raw.PR.id.right
  have kept := (Raw.PR.zero.lt k).or (((get_pr c Raw.PR.zero).right.eq Raw.PR.zero).neg)
  have old := (ancestor_pr (x.comp i) (t.comp i) (c.comp i) y).imp (((p.comp i).lt y).imp
    (prior_pr (x.comp i) (t.comp i) y (p.comp i)))
  refine ((kept.imp (prior_pr x t t p)).and (old.allBound t)).of_iff ?_
  intro M _ _ V A z
  simp only [Support,A.left_pair,A.right_pair]

theorem checkRow_pr (a : Raw.PR f) (b : Raw.PR g) (d : Raw.PR h) :
    Raw.PRPred (fun A z => CheckRow A (f A z) (g A z) (h A z)) := by
  have i := Raw.PR.id.left.left
  have x := a.comp i
  have t := b.comp i
  have c := d.comp i
  have k := Raw.PR.id.left.right
  have p := Raw.PR.id.right
  have u := (parent_pr c k p).and ((condition_pr x t c k p).and
    ((ancestor_pr x t c p).and (support_pr x t c k p)))
  have z := (u.exBound (b.comp Raw.PR.id.left)).allBound (len_pr d)
  refine ((correct_pr (blank_pr a b) b).and ((correct_pr (once_pr a b) b).and z)).of_iff ?_
  intro M _ _ V A i
  simp only [CheckRow,A.left_pair,A.right_pair]
end
end R5WHistory
