import R5ZHZYCoverLetters
import R5ZHZYCoverUniform
import R5ZHZYPhys

/-! 原表上的有界检查。m、b 是外部常数，其余地址及长度均为模型数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYScr
open R5WCode OneY.PairPTO.ACA Second R5WInternal R5WHistory R5ZHZYCover
open R5WPrices (val)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {f g h l : Raw.Func}

/-- 非空附高的首列必须从指宿主的裸头开始。 -/
def Initial (t v : N) : Prop := v = R.zero ∨
  R.zero < len R v ∧ R.zero < len R (get R v R.zero) ∧
  get R (get R v R.zero) R.zero = R.pair (R.S t) R.zero

/-- 开区间右端 n 不参加比较。严格比较只使用原解码器。 -/
def Low (t c a n : N) : Prop := ∀ i < n, a ≤ i → val R c i ≠ cap R t 1 ∧
  W (indexOf decoder.compare.program) (val R c i) (cap R t 1)

noncomputable def Bare (c n : N) : ℕ → N → Prop
  | 0, a => a = n
  | b+1, a => a = n ∨ a < n ∧ val R c a = R.zero ∧ Bare c n b (R.S a)

/-- 在 [a,n) 内猜最先出现的最高头，检验它之前的每一位。 -/
noncomputable def Runs (t c n : N) (b : ℕ) : ℕ → N → Prop
  | 0, a => Low R t c a n ∧ Bare R c n b a
  | m+1, a => Low R t c a n ∨ ∃ i < n, a ≤ i ∧ Low R t c a i ∧
      val R c i = cap R t 1 ∧ Runs t c n b m (R.S i)

def RowOK (m b : ℕ) (t c : N) :=
  (∀ i < len R c, Initial R t (val R c i)) ∧
  ∀ n ≤ len R c, Runs R t c n b m R.zero

def Check (m b : ℕ) : Raw.Pred := fun A u => ∀ j < len A (R5WHistory.index A u),
  let v := get A (R5WHistory.index A u) j
  ∀ t < len A (A.right v), A.left v ≤ t → RowOK A m b t (get A (A.right v) t)

theorem initial_pr (t : Raw.PR f) (v : Raw.PR g) :
    Raw.PRPred (fun A z => Initial A (f A z) (g A z)) := by
  have p := get_pr v Raw.PR.zero
  exact (v.eq Raw.PR.zero).or ((Raw.PR.zero.lt (len_pr v)).and
    ((Raw.PR.zero.lt (len_pr p)).and ((get_pr p Raw.PR.zero).eq (t.succ.pair Raw.PR.zero))))

theorem low_pr (t : Raw.PR f) (c : Raw.PR g) (a : Raw.PR h) (n : Raw.PR l) :
    Raw.PRPred (fun A z => Low A (f A z) (g A z) (h A z) (l A z)) := by
  have x := Raw.PR.id.left
  have i := Raw.PR.id.right
  have v := (get_pr (c.comp x) i).right
  have y := cap_pr 1 (t.comp x)
  have q := (v.eq y).neg.and (call_pr _ decoder.compare.bounded v y)
  refine (((i.lt (a.comp x)).neg.imp q).allBound n).of_iff ?_
  intro M _ _ V A z
  simp only [Low,val,A.left_pair,A.right_pair,not_lt,ne_eq]

theorem bare_pr (b : ℕ) (c : Raw.PR g) (n : Raw.PR l) (a : Raw.PR h) :
    Raw.PRPred (fun A z => Bare A (g A z) (l A z) b (h A z)) := by
  induction b generalizing h with
  | zero => exact a.eq n
  | succ b ih =>
    exact (a.eq n).or ((a.lt n).and (((get_pr c a).right.eq Raw.PR.zero).and (ih a.succ)))

theorem runs_pr (m b : ℕ) (t : Raw.PR f) (c : Raw.PR g) (n : Raw.PR l) (a : Raw.PR h) :
    Raw.PRPred (fun A z => Runs A (f A z) (g A z) (l A z) b m (h A z)) := by
  induction m generalizing f g h l with
  | zero => exact (low_pr t c a n).and (bare_pr b c n a)
  | succ m ih =>
    have x := Raw.PR.id.left
    have i := Raw.PR.id.right
    have u := t.comp x
    have v := c.comp x
    have w := a.comp x
    have q := ((get_pr v i).right.eq (cap_pr 1 u)).and (ih u v (n.comp x) i.succ)
    have s := (i.lt w).neg.and ((low_pr u v w i).and q)
    refine ((low_pr t c a n).or (s.exBound n)).of_iff ?_
    intro M _ _ V A z
    rw [Runs]
    simp only [val,A.left_pair,A.right_pair,not_lt]

theorem row_pr (m b : ℕ) (t : Raw.PR f) (c : Raw.PR g) :
    Raw.PRPred (fun A z => RowOK A m b (f A z) (g A z)) := by
  have x := Raw.PR.id.left
  have i := Raw.PR.id.right
  have u := t.comp x
  have v := c.comp x
  have heads := (initial_pr u (get_pr v i).right).allBound (len_pr c)
  refine (heads.and ((runs_pr m b u v i Raw.PR.zero).allBound (len_pr c).succ)).of_iff ?_
  intro M _ _ V A z
  simp only [RowOK,val,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

theorem program (m b : ℕ) : Raw.PRPred (Check m b) := by
  have x := Raw.PR.id.left
  have i := Raw.PR.id.right
  have v := get_pr (index_pr.comp x) i
  have q := (i.lt (v.comp x).left).neg.imp (row_pr m b i (get_pr (v.comp x).right i))
  refine ((q.allBound (len_pr v.right)).allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V A z
  simp only [Check,A.left_pair,A.right_pair,not_lt]
end
end R5ZHZYScr
