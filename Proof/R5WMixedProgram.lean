import R5WMixedCode

/-! The zero table orders the entire residual. The shape bit is used only
when comparing complete children, outside the zero table. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool OneY.PairPTO.ACA Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g : Raw.Func}

def Bare (z : N) := R.right (get R (get R (layer R z) (R.right z)) R.zero) = R.zero

def Shut (z : N) := Closed R (layer R z) (R.right z)

def value (z k : N) :=
  let c := colAt R (raw R z) k
  norm R (R.pair (number R z) (@ite N (k = R.zero ∧ Bare R z) (propDecidable _) (tail R c) c))

theorem bare_pr (a : Raw.PR f) : Raw.PRPred (fun A z => Bare A (f A z)) :=
  (get_pr (get_pr a.left.left a.right) Raw.PR.zero).right.eq Raw.PR.zero

theorem value_pr (a : Raw.PR f) (k : Raw.PR g) :
    Raw.PR (fun A z => value A (f A z) (g A z)) := by
  have c := col_pr (a.left.left.pair a.right) k
  have b := choose_pr ((k.eq Raw.PR.zero).and (bare_pr a)) ((show Raw.PR tail from compute_pr _ _).comp c) c
  exact (show Raw.PR norm from compute_pr _ _).comp ((add_pr a.left.right a.right).pair b)

def Before (z v : N) := ∃ k < len R (layer R v), present R v k ∧
  (∀ i < k, present R v i → present R z i ∧ value R z i = value R v i) ∧
  (¬present R z k ∨ EarlierCol R D (value R z k) (value R v k))

theorem before_pr : R5WInternal.Reads (fun A => Before A D) := by
  intro _ _ a b
  have z := a.comp Raw.PR.id.left
  have v := b.comp Raw.PR.id.left
  have k := Raw.PR.id.right
  have x := z.comp Raw.PR.id.left
  have y := v.comp Raw.PR.id.left
  have pre := ((present_pr y k).imp ((present_pr x k).and
    ((value_pr x k).eq (value_pr y k)))).allBound k
  have t := earlier_pr D (value_pr z k) (value_pr v k)
  refine (((present_pr v k).and (pre.and ((present_pr z k).neg.or t))).exBound
    (len_pr b.left.left)).of_iff ?_
  intro M _ _ V B u
  simp only [Before,layer,B.left_pair,B.right_pair]

def Mixed (z v : N) :=
  (Shut R z ∧ (¬Shut R v ∨ CleanLT R D z v)) ∨
  (¬Shut R z ∧ ¬Shut R v ∧ ((Bare R z ∧ ¬Bare R v) ∨ ((Bare R z ↔ Bare R v) ∧ Before R D z v)))

def lt : Raw.Pred := fun A t => Mixed A D (A.left t) (A.right t)

theorem lt_pr : Raw.PRPred (lt D) := by
  have x := Raw.PR.id.left
  have y := Raw.PR.id.right
  have a := closed_pr x.left.left x.right
  have b := closed_pr y.left.left y.right
  have c := bare_pr x
  have d := bare_pr y
  exact (a.and (b.neg.or (clean_pr D x y))).or (a.neg.and (b.neg.and
    ((c.and d.neg).or ((c.iff d).and (before_pr D x y)))))

theorem lt_pair (x y : N) : lt D R (R.pair x y) ↔ Mixed R D x y := by
  rw [lt,R.left_pair,R.right_pair]

theorem before_congr {E : Decoder m} (e : E.compare = D.compare) : Before R E = Before R D := by
  have h : EntryLT R E = EntryLT R D := by funext x y; rw [EntryLT,EntryLT,e]
  funext x y
  simp only [Before,EarlierCol,h]

theorem lt_congr {E : Decoder m} (e : E.compare = D.compare) (z : N) : lt E R z ↔ lt D R z := by
  have h : EntryLT R E = EntryLT R D := by funext x y; rw [EntryLT,EntryLT,e]
  simp only [lt,Mixed,before_congr R D e,CleanLT,EarlierCol,h]
end
end R5WMixed
