import R5WCrossSizeTable
import R5WFreezeRecord

/-! 每列和每头各收一单位，连同其所有附高，取当前位置起的整层后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WCrossSize
open R5WInternal R5WCode R5WBlocks R5WPool R5WBranches R5WFreeze OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {i j x y z u n k a b : N}

theorem sum_zero (c : Bool) (x : N) : sum R c x R.zero = R.zero := init R _ _ _

theorem sum_step (c : Bool) (x i : N) : sum R c x (R.S i) =
    add R (sum R c x i) (R.S (piece R c (table R x) x i)) := by
  unfold sum subtotal;rw [step];simp only [advance,R.left_pair,R.right_pair]

theorem column_step (p : ArrayOK R x) (l : i < len R x) :
    sum R true x (R.S i) = add R (sum R true x i) (R.S (heads R (get R x i))) := by
  rw [sum_step];simp only [piece,if_true,entry R (p.2.1 _ l),R.right_pair]

theorem head_step (p : ArrayOK R x) (l : i < len R x) :
    sum R false x (R.S i) = add R (sum R false x i) (R.S (mass R (R.right (get R x i)))) := by
  rw [sum_step];simp only [piece,Bool.false_eq_true,if_false,
    entry R ((right_le R _).trans_lt (p.2.1 _ l)),R.left_pair]

theorem sum_strict (c : Bool) (x : N) : StrictMono (sum R c x) := by
  have fn : Fn R.M (sum R c x) := (number_fn R (loop_pr Raw.PR.zero (advance_pr c))).comp
    (pair_fn R (R.M.K (R.pair (table R x) x)) R.M.idFn)
  intro i j l
  suffices h : ∀ k, i < k → sum R c x i < sum R c x k from h j l
  apply induction_num R (((R.M.K i).lt R.M.idFn).imp ((R.M.K _).lt fn))
  · exact fun e => ((zero_le R _).not_gt e).elim
  intro k ih e
  have m : sum R c x i ≤ sum R c x k := by
    rcases ((lt_next R).mp e).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (ih lt).le
  rw [sum_step];apply m.trans_lt
  have t := shift_strict R (sum R c x k) ((lt_next R).mpr (zero_le R (piece R c (table R x) x k)))
  rw [add,PA.Arithmetic.add_zero] at t;exact t

def suffix (x i : N) := remaining.count R (sum R true x i) (mass R x)
def weight (z : N) := suffix R (word R z) (col R z)

theorem suffix_pr {f g : Raw.Func} (p : Raw.PR f) (q : Raw.PR g) :
    Raw.PR (fun A z => suffix A (f A z) (g A z)) :=
  remaining.count_pr.comp ((sum_pr true p q).pair (sum_pr true p (len_pr p)))

theorem weight_pr : Raw.PR (fun A z => weight A z) := suffix_pr loc_pr.left.left loc_pr.right

theorem suffix_add (l : i ≤ len R x) : add R (sum R true x i) (suffix R x i) = mass R x :=
  count_add R ((sum_strict R true x).monotone l)

theorem suffix_le (l : i ≤ len R x) : suffix R x i ≤ mass R x :=
  (shift_ge R _ _).trans_eq (suffix_add R l)

theorem strict (l : i < j) (h : j < len R x) : suffix R x j < suffix R x i :=
  count_strict R (sum_strict R true x l) (sum_strict R true x h)

theorem same (e : word R z = word R y) (l : col R z < col R y) (h : col R y < len R (word R z)) :
    weight R y < weight R z := by rw [weight,weight,← e];exact strict R l h

theorem moved (h : Step R z y) : weight R y < weight R z := by
  apply same R _ h.1 h.2.1
  simp only [R5WBranches.word,h.2.2.1,layer,site,R.left_pair]

theorem nested (p : Arrays R x) (l : i < len R x) (h : j < len R (get R x i)) :
    mass R (R.right (get R (get R x i) j)) < suffix R x i := by
  have c := p x le_rfl
  have a := (sum_strict R false (get R x i)).monotone ((next R).mpr h)
  rw [head_step R (p _ (c.2.1 i l).le) h] at a
  have b : mass R (R.right (get R (get R x i) j)) < heads R (get R x i) :=
    (next R).mp ((shift_ge R _ _).trans a)
  apply b.trans
  apply (shift_strict R (sum R true x i)).lt_iff_lt.mp
  rw [suffix_add R l.le]
  have v := (sum_strict R true x).monotone ((next R).mpr l)
  rw [column_step R c l,add,PA.Arithmetic.add_step] at v
  exact (next R).mp v

/-- 附高可位于发送者本列，亦可位于其后缀的任意列。 -/
theorem inside (p : Arrays R x) (lo : a ≤ i) (l : i < len R x) (h : j < len R (get R x i))
    (e : y = R.right (get R (get R x i) j)) (v : b < len R y) : suffix R y b < suffix R x a := by
  have t := (suffix_le R v.le).trans_lt (e.symm ▸ nested R p l h : mass R y < suffix R x i)
  rcases lo.eq_or_lt with rfl|lt
  · exact t
  exact t.trans (strict R lt l)
end
end R5WCrossSize
