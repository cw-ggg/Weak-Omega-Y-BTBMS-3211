import R5WPoolBest

/-! 模型内按码制表。每个码同时按层词及列两种读法计数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WCrossSize
open R5WInternal R5WCode R5WBlocks R5WPool OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g t : Raw.Func} {i j n : N}

section
variable (a : Raw.PR f) (b : Raw.PR g)

def loop : Raw.Func := fun A z => (A.total (.prec a.choose b.choose)
  ⟨a.choose_spec.1,b.choose_spec.1⟩ z).choose

theorem loop_pr : Raw.PR (loop a b) :=
  ⟨.prec a.choose b.choose,⟨a.choose_spec.1,b.choose_spec.1⟩,fun A z =>
    (A.total (.prec a.choose b.choose) ⟨a.choose_spec.1,b.choose_spec.1⟩ z).choose_spec⟩

def run (x i : N) := loop a b R (R.pair x i)

theorem run_eval (x i : N) : R.run (.prec a.choose b.choose) (R.pair x i) (run R a b x i) :=
  (R.total (.prec a.choose b.choose) ⟨a.choose_spec.1,b.choose_spec.1⟩ (R.pair x i)).choose_spec

theorem init (x : N) : run R a b x R.zero = f R x :=
  (R.run_iff (a.choose_spec.2 R x)).mp ((R.prec_zero _ _ _ _).mp (run_eval R a b x _))

theorem step (x i : N) : run R a b x (R.S i) = g R (R.pair x (R.pair i (run R a b x i))) := by
  symm
  apply (R.run_iff (run_eval R a b x _)).mp
  exact (R.prec_succ _ _ _ _ _).mpr ⟨_,run_eval R a b x i,b.choose_spec.2 R _⟩
end

theorem pair_fn {u v : N → N} (a : Fn R.M u) (b : Fn R.M v) :
    Fn R.M (fun i => R.pair (u i) (v i)) := by rw [R.p]; exact a.pair b

theorem count_self (i : N) : remaining.count R i i = R.zero := by
  suffices h : ∀ j, j ≤ i → remaining.count R i j = R.zero from h i le_rfl
  apply induction_num R ((R.M.idFn.le (R.M.K i)).imp ((remaining.admitted R i).eq (R.M.K _)))
  · exact fun _ => remaining.init R i
  intro j ih l
  have lt := (next R).mp l
  rw [remaining.step,if_neg,ih lt.le]
  simp [Scan.sees,remaining,R.left_pair,R.right_pair,lt]

theorem count_succ (l : i ≤ n) : remaining.count R i (R.S n) = R.S (remaining.count R i n) := by
  rw [remaining.step,if_pos];simp [Scan.sees,remaining,R.left_pair,R.right_pair,l]

theorem count_add (l : i ≤ n) : add R i (remaining.count R i n) = n := by
  suffices h : ∀ k, i ≤ k → add R i (remaining.count R i k) = k from h n l
  have start : add R i (remaining.count R i i) = i := by rw [count_self,add,PA.Arithmetic.add_zero]
  apply induction_num R (((R.M.K i).le R.M.idFn).imp
    ((add_fn R (R.M.K i) (remaining.admitted R i)).eq R.M.idFn))
  · intro e;rw [← le_antisymm e (zero_le R i)];exact start
  intro k ih e
  rcases e.eq_or_lt with q|q
  · rw [← q];exact start
  have v := (lt_next R).mp q
  rw [count_succ R v,add,PA.Arithmetic.add_step];exact congrArg R.S (ih v)

theorem count_strict (l : i < j) (h : j < n) : remaining.count R j n < remaining.count R i n := by
  have base : remaining.count R j j < remaining.count R i j := by
    rw [count_self,← count_self R i]
    exact remaining.strict R (by simp [Scan.sees,remaining,R.left_pair,R.right_pair]) l
  suffices g : ∀ k, j ≤ k → remaining.count R j k < remaining.count R i k from g _ h.le
  apply induction_num R (((R.M.K j).le R.M.idFn).imp
    ((remaining.admitted R j).lt (remaining.admitted R i)))
  · intro e; rw [← le_antisymm e (zero_le R j)]; exact base
  intro k ih e
  rcases e.eq_or_lt with eq|lt
  · rw [← eq]; exact base
  have a := (lt_next R).mp lt
  rw [count_succ R a,count_succ R (l.le.trans a),lt_next,next]; exact ih a

/-- 从尾栈跳过指定数目的条目。 -/
def skip (x i : N) := run R Raw.PR.id Raw.PR.id.right.right.left x i

theorem skip_fn (x : N) : Fn R.M (skip R x) :=
  (number_fn R (loop_pr Raw.PR.id Raw.PR.id.right.right.left)).comp (pair_fn R (R.M.K x) R.M.idFn)

theorem skip_init (x : N) : skip R x R.zero = x := init R _ _ _

theorem skip_step (x i : N) : skip R x (R.S i) = R.left (skip R x i) := by
  unfold skip;rw [step];simp only [R.right_pair]

theorem skip_pair (x v : N) : ∀ i, skip R (R.pair x v) (R.S i) = skip R x i := by
  have a : Fn R.M R.S := number_fn R Raw.PR.id.succ
  apply induction_num R (((skip_fn R (R.pair x v)).comp a).eq (skip_fn R x))
  · rw [skip_step,skip_init,skip_init,R.left_pair]
  intro i ih;rw [skip_step,ih,skip_step]

def fetch (tab n k : N) := R.right (skip R tab (remaining.count R (R.S k) n))

theorem fetch_pr (a : Raw.PR f) (b : Raw.PR g) (c : Raw.PR t) :
    Raw.PR (fun A z => fetch A (f A z) (g A z) (t A z)) :=
  ((loop_pr Raw.PR.id Raw.PR.id.right.right.left).comp
    (a.pair (remaining.count_pr.comp (c.succ.pair b)))).right

/-- 单元贡献，`true` 表示层词中的列，`false` 表示列中的头。 -/
def piece (cols : Bool) (tab n i : N) :=
  let cell := get R n i
  if cols then R.right (fetch R tab n cell) else R.left (fetch R tab n (R.right cell))

def advance (cols : Bool) : Raw.Func := fun A z => add A (A.right (A.right z))
  (A.S (piece A cols (A.left (A.left z)) (A.right (A.left z)) (A.left (A.right z))))

theorem advance_pr (cols : Bool) : Raw.PR (advance cols) := by
  have x := Raw.PR.id.left.left
  have y := Raw.PR.id.left.right
  have c := get_pr y Raw.PR.id.right.left
  cases cols
  · exact add_pr Raw.PR.id.right.right (fetch_pr x y c.right).left.succ
  exact add_pr Raw.PR.id.right.right (fetch_pr x y c).right.succ

def subtotal (cols : Bool) (tab n k : N) := run R Raw.PR.zero (advance_pr cols) (R.pair tab n) k

theorem subtotal_pr (cols : Bool) (a : Raw.PR f) (b : Raw.PR g) (c : Raw.PR t) :
    Raw.PR (fun A z => subtotal A cols (f A z) (g A z) (t A z)) :=
  (loop_pr Raw.PR.zero (advance_pr cols)).comp ((a.pair b).pair c)

def nextTable : Raw.Func := fun A z =>
  let n := A.left (A.right z)
  let tab := A.right (A.right z)
  A.pair tab (A.pair (subtotal A true tab n (len A n)) (subtotal A false tab n (len A n)))

theorem table_pr : Raw.PR nextTable := by
  have n := Raw.PR.id.right.left
  have tab := Raw.PR.id.right.right
  exact tab.pair ((subtotal_pr true tab n (len_pr n)).pair (subtotal_pr false tab n (len_pr n)))

def table (n : N) := run R Raw.PR.zero table_pr R.zero n

theorem tab_pr : Raw.PR (fun A z => table A z) :=
  (loop_pr Raw.PR.zero table_pr).comp (Raw.PR.zero.pair Raw.PR.id)

def sum (cols : Bool) (n i : N) := subtotal R cols (table R n) n i

theorem sum_pr (cols : Bool) (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PR (fun A z => sum A cols (f A z) (g A z)) := subtotal_pr cols (tab_pr.comp a) a b

def mass (n : N) := sum R true n (len R n)
def heads (n : N) := sum R false n (len R n)

theorem table_step (n : N) : table R (R.S n) = R.pair (table R n) (R.pair (mass R n) (heads R n)) := by
  unfold table;rw [step];simp only [nextTable,R.left_pair,R.right_pair];rfl

theorem entry (h : i < n) : fetch R (table R n) n i = R.pair (mass R i) (heads R i) := by
  have fn : Fn R.M (fun k => fetch R (table R k) k i) := by
    have a := number_fn R (fetch_pr (tab_pr.comp Raw.PR.id.left) Raw.PR.id.left Raw.PR.id.right)
    have b := a.comp (pair_fn R R.M.idFn (R.M.K i))
    simpa only [Function.comp_def,R.left_pair,R.right_pair,id_eq] using b
  suffices t : ∀ k, i < k → fetch R (table R k) k i = R.pair (mass R i) (heads R i) from t n h
  apply induction_num R (((R.M.K i).lt R.M.idFn).imp (fn.eq (R.M.K _)))
  · exact fun l => ((zero_le R i).not_gt l).elim
  intro k ih l
  rcases ((lt_next R).mp l).eq_or_lt with rfl|lt
  · rw [fetch,table_step,count_self,skip_init,R.right_pair]
  rw [fetch,table_step,count_succ R ((next R).mpr lt),skip_pair];exact ih lt
end
end R5WCrossSize
