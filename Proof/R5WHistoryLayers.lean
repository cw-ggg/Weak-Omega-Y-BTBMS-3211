import R5WHistoryAddress

/-! Test the entire table and the transfer to every attached height. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WHistory
open R5WInternal R5WCode OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h l : Raw.Func}

def Below (x i r : N) := Ancestor R x i (get R x i) r

def Continuous (x b t : N) := ∀ r < t, b ≤ r → Below R x t r →
  ∀ i < t, r < i → Below R x i r

def Listed (u b x : N) := ∃ j < len R (index R u), get R (index R u) j = R.pair b x

def Attached (x b y z : N) := len R z = add R b (len R y) ∧ Agree R z x b ∧
  ∀ i < len R y, get R z (add R b i) = get R y i

def Heights (u x t : N) := ∀ k < len R (get R x t),
  let y := R.right (get R (get R x t) k)
  ∃ j < len R (index R u), let v := get R (index R u) j
    R.left v = R.S t ∧ Attached R x (R.S t) y (R.right v)

def Layer (u b x : N) := b ≤ len R x ∧ ∀ t < len R x, b ≤ t →
  CheckRow R x t (get R x t) ∧ Continuous R x b t ∧ Heights R u x t ∧
    ∀ p < b, b = R.S p → Below R x t p

def Inspect (u : N) := Listed R u R.zero u ∧ ∀ j < len R (index R u),
  let v := get R (index R u) j
  Layer R u (R.left v) (R.right v)

theorem below_pr (x : Raw.PR f) (i : Raw.PR g) (r : Raw.PR h) :
    Raw.PRPred (fun A z => Below A (f A z) (g A z) (h A z)) := ancestor_pr x i (get_pr x i) r

theorem continuous_pr (x : Raw.PR f) (b : Raw.PR g) (t : Raw.PR h) :
    Raw.PRPred (fun A z => Continuous A (f A z) (g A z) (h A z)) := by
  have i := Raw.PR.id.right
  have y := Raw.PR.id.left
  have a := ((y.right.lt i).imp (below_pr (x.comp y.left) i y.right)).allBound (t.comp y)
  have z := (i.lt (b.comp y)).neg.imp ((below_pr (x.comp y) (t.comp y) i).imp a)
  refine (z.allBound t).of_iff ?_
  intro M _ _ V A n
  simp only [Continuous,A.left_pair,A.right_pair,not_lt]

theorem attached_pr (x : Raw.PR f) (b : Raw.PR g) (y : Raw.PR h) (z : Raw.PR l) :
    Raw.PRPred (fun A i => Attached A (f A i) (g A i) (h A i) (l A i)) := by
  have n := Raw.PR.id.left
  have i := Raw.PR.id.right
  have eq := (get_pr (z.comp n) (add_pr (b.comp n) i)).eq (get_pr (y.comp n) i)
  refine (((len_pr z).eq (add_pr b (len_pr y))).and
    ((agree_pr z x b).and (eq.allBound (len_pr y)))).of_iff ?_
  intro M _ _ V A n
  simp only [Attached,A.left_pair,A.right_pair]

theorem heights_pr (u : Raw.PR f) (x : Raw.PR g) (t : Raw.PR h) :
    Raw.PRPred (fun A z => Heights A (f A z) (g A z) (h A z)) := by
  have i := Raw.PR.id.left.left
  have c := get_pr x t
  have v := get_pr (index_pr.comp (u.comp i)) Raw.PR.id.right
  have y := (get_pr (c.comp i) Raw.PR.id.left.right).right
  have ok := (v.left.eq (t.comp i).succ).and (attached_pr (x.comp i) (t.comp i).succ y v.right)
  refine ((ok.exBound (len_pr (index_pr.comp (u.comp Raw.PR.id.left)))).allBound (len_pr c)).of_iff ?_
  intro M _ _ V A n
  simp only [Heights,A.left_pair,A.right_pair]

theorem layer_pr (u : Raw.PR f) (b : Raw.PR g) (x : Raw.PR h) :
    Raw.PRPred (fun A z => Layer A (f A z) (g A z) (h A z)) := by
  have i := Raw.PR.id.left
  have t := Raw.PR.id.right
  have a := x.comp i
  have y := b.comp i
  have host := (((b.comp i.left).eq t.succ).imp (below_pr (x.comp i.left) i.right t)).allBound y
  have p := (t.lt y).neg.imp ((checkRow_pr a t (get_pr a t)).and
    ((continuous_pr a y t).and ((heights_pr (u.comp i) a t).and host)))
  refine (((len_pr x).lt b).neg.and (p.allBound (len_pr x))).of_iff ?_
  intro M _ _ V A n
  simp only [Layer,A.left_pair,A.right_pair,not_lt]

theorem inspect_pr : Raw.PRPred (fun A z => Inspect A z) := by
  have u := Raw.PR.id.left
  have v := get_pr (index_pr.comp u) Raw.PR.id.right
  have r := (v.eq (Raw.PR.zero.pair u)).exBound (len_pr index_pr)
  refine (r.and ((layer_pr u v.left v.right).allBound (len_pr index_pr))).of_iff ?_
  intro M _ _ V A n
  simp only [Inspect,Listed,A.left_pair,A.right_pair]

variable {R} {u b x t : N}

theorem Inspect.layer (a : Inspect R u) (m : Listed R u b x) : Layer R u b x := by
  obtain ⟨j,h,e⟩ := m
  have p := a.2 j h
  simp only [e,R.left_pair,R.right_pair] at p;exact p

theorem Inspect.root (a : Inspect R u) : Layer R u R.zero u := a.layer a.1

theorem Inspect.child (a : Inspect R u) (m : Listed R u b x) (l : t < len R x) (ge : b ≤ t)
    {k : N} (h : k < len R (get R x t)) :
    ∃ z, Listed R u (R.S t) z ∧ Attached R x (R.S t) (R.right (get R (get R x t) k)) z := by
  obtain ⟨j,d,e,f⟩ := ((a.layer m).2 t l ge).2.2.1 k h
  refine ⟨_,⟨j,d,?_⟩,f⟩
  rw [← e,R.pair_unpair]
end
end R5WHistory
