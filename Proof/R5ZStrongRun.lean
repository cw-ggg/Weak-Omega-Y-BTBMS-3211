import R5ZStrongRows

/-! arithmetic.cpp 的 `strong`，使用未压缩的自然数词与原生弱侧整列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.StrongRun
open OmegaY.Normalization Scale Machine
open OmegaY.Expansion Dynamics
open R5Z.Letter

variable {s t r : Expr}

def changeLast (f : ℕ → ℕ) (w : List ℕ) := (w.reverse.modifyHead f).reverse

theorem changeLast_append (f : ℕ → ℕ) (w : List ℕ) (a : ℕ) :
    changeLast f (w ++ [a]) = w ++ [f a] := by
  simp [changeLast]

def source (w : List ℕ) := (feed (changeLast Nat.pred w)).raw.cache

/-- 分列前先降低末数，搬完全部列并解码后才升高新末数。 -/
def openWord (w : List ℕ) : List ℕ :=
  changeLast Nat.succ (readQuick (insertRoot (source w)).cache)

/-- 对含 2 或长度不超过 1 的输入直接走截断分支。 -/
def strong (w : List ℕ) : List ℕ :=
  if 2 ∈ w ∨ w.length ≤ 1 then fromTwo w else openWord w

/-- 无 2 单根词上，程序的完整三角表逐字等于分列循环。 -/
theorem open_rows (u : NoTwo s) :
    rows (insertRoot (source s.val)) = moveTable (rows (source s.val)) := by
  obtain ⟨t,⟨x,p⟩,_⟩ := open_exists u
  obtain ⟨m,_,r,_,a,b,z,_⟩ := predecessors p
  have down : changeLast Nat.pred s.val = r.val := by
    rw [a,changeLast_append]
    exact b.symm
  unfold source
  rw [down]
  exact z.table_eq (quickInput_ok r)

theorem openWord_eq (u : OpenRoot s t) : openWord s.val = t.val := by
  obtain ⟨x,p⟩ := u
  obtain ⟨m,n,r,v,a,b,z,c,d⟩ := predecessors p
  have down : changeLast Nat.pred s.val = r.val := by
    rw [a,changeLast_append]
    exact b.symm
  have up : changeLast Nat.succ v.val = t.val := by
    rw [c,changeLast_append]
    exact d.symm
  unfold openWord source
  rw [down]
  change changeLast Nat.succ (readQuick (insertRoot (quickInput r)).cache) = _
  rw [readQuick_eq,(z.records (quickInput_ok r)).cache.read]
  exact up

theorem strong_eq (e : Epsilon s) (u : OpenStrong s t) : strong s.val = t.val := by
  have w : ¬ s.val.length ≤ 1 := e.wide.not_ge
  unfold strong
  simp only [w,or_false]
  unfold OpenStrong at u
  by_cases m : 2 ∈ s.val
  · rw [if_pos m] at u ⊢
    exact u.symm
  rw [if_neg m] at u ⊢
  exact openWord_eq u

/-- 在标准 ε 域上，可执行函数的图就是 `OpenStrong`。 -/
theorem graph (e : Epsilon s) : strong s.val = t.val ↔ OpenStrong s t := by
  refine ⟨fun h => ?_,strong_eq e⟩
  obtain ⟨r,g,_⟩ := strong_total e
  have eq : r = t := Subtype.ext ((strong_eq e g).symm.trans h)
  exact eq ▸ g

theorem correct (e : Epsilon s) : ∃! t : Expr, strong s.val = t.val ∧ OpenStrong s t := by
  simp only [graph e,and_self]
  exact strong_total e

/-- 数词的合法性也由程序图给出。 -/
def output (s : Expr) (e : Epsilon s) : Expr :=
  ⟨strong s.val,by
    obtain ⟨t,⟨h,_⟩,_⟩ := correct e
    rw [h];exact t.property⟩

theorem output_graph (e : Epsilon s) : OpenStrong s (output s e) := (graph e).mp rfl

theorem output_spec (e : Epsilon s) :
    Letter.Strong (output s e) ∧ Relative (output s e) ∧ normal (output s e) = s :=
  (strong_iff e).mp (output_graph e)

theorem output_rank (e : Epsilon s) : rank (output s e) = rank s :=
  strong_rank e (output_graph e)

theorem output_order (e : Epsilon s) (f : Epsilon r) :
    Dynamics.Lex s r ↔ Dynamics.Lex (output s e) (output r f) :=
  strong_order e f (output_graph e) (output_graph f)

theorem inverse (u : Letter.Strong t) (q : Relative t) : strong (normal t).val = t.val :=
  strong_eq u.image (open_normal u q)

end R5Z.StrongRun
