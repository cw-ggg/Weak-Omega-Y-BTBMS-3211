import R5ZTipDepthNative

namespace R5ZTermGeneral
open R5Z.Cantor.Queries
open R5ZTipDepth (Machine Edge Solved enough more finite run eval limit value success)

variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z}
  {H : X → Prop} {x : X} {n : ℕ} {z : Z}

def FiniteOn (A : LiftRun X) (P : Machine X Z) (H : X → Prop) : Prop :=
  ∀ x, H x → ∃ n, enough A P n x = true

theorem ofAcc (h : ∀ x, H x → Acc (Edge A P) x) : FiniteOn A P H :=
  fun x v => finite.mpr (h x v)

theorem ofSolved (s : Solved A D P H) : FiniteOn A P H := by
  intro x v
  obtain ⟨k,t⟩ := s.terminates x v
  refine ⟨k,?_⟩
  have e := t k le_rfl
  unfold eval at e
  split at e
  · assumption
  contradiction

/-- 搜索谓词只读取有限的调用树。存在性证明在执行时擦除。 -/
def least (h : ∃ n, enough A P n x = true) : ℕ := Nat.find h

theorem least_iff (h : ∃ n, enough A P n x = true) :
    enough A P n x = true ↔ least h ≤ n :=
  ⟨fun e => Nat.find_min' h e,fun l => more (Nat.find_spec h) l⟩

theorem least_eval (h : ∃ n, enough A P n x = true) :
    eval A D P n x = if least h ≤ n then some (limit A D P x) else none := by
  unfold eval
  by_cases a : enough A P n x = true
  · rw [if_pos a,if_pos ((least_iff h).mp a),value a]
  rw [if_neg a,if_neg (mt (least_iff h).mpr a)]

variable (test : DecidablePred H) (h : FiniteOn A P H)

/-- 域外返回 `none`。域内 `some n` 给出 `enough` 首次为真的预算。 -/
def depth (x : X) : Option ℕ :=
  @dite (Option ℕ) (H x) (test x) (fun v => some (least (h x v))) (fun _ => none)

/-- 许可头上一次运行给出最终值，未许可时直接拒绝。 -/
def resolve (D : LiftRun Z) (x : X) : Option Z :=
  (depth test h x).bind fun k => run A D P k x

theorem depth_eq (v : H x) : depth test h x = some (least (h x v)) := by
  rw [depth,dif_pos v]

theorem outside (v : ¬ H x) : depth test h x = none ∧ resolve test h D x = none := by
  rw [resolve,depth,dif_neg v]
  exact ⟨rfl,rfl⟩

theorem depth_iff : depth test h x = some n ↔
    H x ∧ enough A P n x = true ∧ ∀ k < n, enough A P k x = false := by
  by_cases v : H x
  · rw [depth_eq test h v,Option.some.injEq,and_iff_right v]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec (h x v),fun _ l => Bool.eq_false_iff.mpr (Nat.find_min (h x v) l)⟩
    rintro ⟨a,b⟩
    refine Nat.le_antisymm ((least_iff (h x v)).mp a) (Nat.le_of_not_lt fun l => ?_)
    exact Bool.false_ne_true ((b _ l).symm.trans (Nat.find_spec (h x v)))
  simp [depth,v]

theorem depth_isSome : (depth test h x).isSome = true ↔ H x := by
  by_cases v : H x <;> simp [depth,v]

theorem resolve_eq (v : H x) : resolve test h D x = limit A D P x := by
  rw [resolve,depth_eq test h v,Option.bind_some]
  exact value (Nat.find_spec (h x v))

theorem stable (e : depth test h x = some n) {m : ℕ} (l : n ≤ m) :
    run A D P m x = resolve test h D x ∧ eval A D P m x = some (resolve test h D x) := by
  obtain ⟨v,a,_⟩ := (depth_iff test h).mp e
  have i := more a l
  rw [resolve_eq test h v,eval,if_pos i,value i]
  exact ⟨rfl,rfl⟩

/-- 有值时首次足深正是首次成功。最终无值时任何深度都不能成功。 -/
theorem run_iff (e : depth test h x = some n) {m : ℕ} :
    run A D P m x = some z ↔ n ≤ m ∧ resolve test h D x = some z := by
  obtain ⟨v,_,_⟩ := (depth_iff test h).mp e
  rw [depth_eq test h v,Option.some.injEq] at e
  rw [R5ZTipDepth.graph,least_iff (h x v),e,resolve_eq test h v]

theorem resolve_some : resolve test h D x = some z ↔ H x ∧ ∃ m, run A D P m x = some z := by
  by_cases v : H x
  · rw [resolve_eq test h v,and_iff_right v,success]
  simp [(outside test h (D:=D) v).2,v]

theorem resolve_none : resolve test h D x = none ↔ ¬ H x ∨ ∀ m, run A D P m x = none := by
  simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def,resolve_some]
  by_cases v : H x
  · simp only [v,true_and,not_true_eq_false,false_or,not_exists]
    exact forall_comm
  simp [v]

/-- 只需稳定头的直接调用也在许可域，便可代换内部读写器的递归参数。 -/
theorem terminal_eq (i : ∀ z ∈ R5ZTipDepth.inner P x, H z) :
    R5ZTipDepth.resolve A D P (resolve test h D) x =
      R5ZTipDepth.resolve A D P (limit A D P) x :=
  R5ZTipDepth.resolve_eq fun z m => resolve_eq test h (i z m)

end R5ZTermGeneral
