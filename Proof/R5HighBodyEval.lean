import R5HighBodyPath

/-! 两类位的分派和空格规则。零阶段或其它时刻的活性由行的 active 判定。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef Function
open R5HighAux.Old
open R5HighCuts (Slice)
noncomputable section
variable {B : Base} {K r : ℕ}

/-- 遮住当前查询数据，所有原子看到同一份背景。 -/
def hide (K i : ℕ) := if i < K+1 then i else K+2

theorem hide_base (t : Time K B) (x z : Obj B) :
    inputs (digits B t) x z ∘ hide K = base t z := by
  funext i
  by_cases l : i < K+1
  · simp [base,hide,l,inputs]
  simp [base,hide,l,inputs]

namespace Atoms
variable (A : Atoms K r) {J : Oracle K r B} {t : Time K B} {z : Obj B} {s : Slice B.H}
local infixr:67 " ::: " => Hist.cons

def branch (b : Bool) (p : Code K r) : Code K r :=
  .both (pureCode K r (bit_def b (slot_term 0) (slot_term (K+2)))).choose
    (reindex p (0 ::: Nat.succ ∘ hide K))

def body : Code K r := .both (reindex A.active (hide K))
  (alt (someOrd (branch false A.kept)) (.ex (branch true A.selected)))

theorem branch_eval (b : Bool) (p : Code K r) (x y : Obj B) :
    (branch b p).eval J (y ::: inputs (digits B t) x z) ↔
      bit B b y = x ∧ p.eval J (y ::: base t z) := by
  rw [branch,both_eval,(pureCode K r (bit_def b (slot_term 0) (slot_term (K+2)))).choose_spec]
  refine and_congr ?_ (use_eval p _ ?_)
  · change (bit B b y = inputs (digits B t) x z (K+1)) ↔ _
    simp [inputs]
  funext j
  cases j with
  | zero => rfl
  | succ i => exact congrFun (hide_base t x z) i

theorem inactive (h : ¬A.active.eval J (base t z)) (x : Obj B) :
    ¬A.body.eval J (inputs (digits B t) x z) := by
  rw [body,both_eval,reindex_eval,hide_base]
  exact fun u => h u.1

variable (h : A.Matches J t z s)
include h

theorem eval (x : Obj B) : A.body.eval J (inputs (digits B t) x z) ↔
    (∃ a, flag B a = x ∧ s.kept a) ∨ (∃ y, chosen B y = x ∧ s.selected y) := by
  simp only [body,both_eval,reindex_eval,hide_base,h.active,true_and,alt_eval,someOrd_eval,
    ex_eval,branch_eval,A.kept_eval h,A.selected_eval h,flag,chosen]

theorem eval_flag (a : O B.H) : A.body.eval J (inputs (digits B t) (flag B a) z) ↔
    s.kept a := by
  simp only [A.eval h,(flag_inj B).eq_iff,Ne.symm (disjoint _ _),false_and,exists_false,
    or_false,exists_eq_left]

theorem eval_chosen (x : Obj B) : A.body.eval J (inputs (digits B t) (chosen B x) z) ↔
    s.selected x := by
  simp only [A.eval h,(chosen_inj B).eq_iff,disjoint,false_and,exists_false,false_or,exists_eq_left]

end Atoms
end
end R5HighBody
