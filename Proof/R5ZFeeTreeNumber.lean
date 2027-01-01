import R5ZFeeBoundaryMain
import R5ZSupportYParent
import R5ZOYInsert
/-! 同列根的预报不使用插入区间。由此在有序表上逐项比较原生整数，不用任何返回许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
variable {s t : Expr} {A : Table} {x y k i j d : ℕ}

def slice (s : Expr) (x y : ℕ) := (s.val.drop x).take (y-x)
def tree (s : Expr) (x : ℕ) := slice s x (endpoint (code s) x)

theorem size (b : x < len s) : (tree s x).length = endpoint (code s) x - x := by
  have l := (block (code_order _) (b.trans_eq (code_n s).symm)).bound.trans_eq (code_n _)
  rw [tree,slice,List.length_take,List.length_drop,min_eq_left (Nat.sub_le_sub_right l x)]

theorem at_tree (a : k < (tree s x).length) : (tree s x)[k] = num s.val (x+k) := by
  unfold tree slice at *
  rw [List.getElem_take,List.getElem_drop,num,List.getElem?_eq_getElem (by
    rw [List.length_take,List.length_drop] at a;omega)]
  rfl

theorem vacant (e : col A x = col A (x+d)) : OY.Exit A x d := by
  intro t g l b
  have z : col A x g t := by rw [e];exact b
  exact l.not_gt (Table.lt z)

theorem fixed (e : col (code s) x = col (code s) (x+d))
    (a : (code s).Slide (code t) x d j) (p : (code t).Same (code s) (x+d+1))
    (z : 0 < x) (l : x ≤ i) (w : i < j) (b : i < len s) (c : i+d < len t) :
    num s.val i = num t.val (i+d) := by
  have f : OY.Exit (code t) x d := fun ⦃_ _⦄ k u => vacant e k ((p (Nat.lt_succ_self _)).mp u)
  have u := (retain_of_exit a f).digit w (z.trans_le l) b (by rw [push_right l];exact c)
  rw [push_right l] at u
  rw [num,num,u]

theorem equal_root (e : col (code s) x = col (code s) (x+d)) (z : 0 < x) (b : x+d < len s) :
    num s.val x = num s.val (x+d) := by
  have r : (code s).Return x (x+d) := by intro h i _;rw [e]
  exact fixed e (Failure.start (code_order _) r) (.refl _ _) z le_rfl (Nat.lt_succ_self _) (by omega) b

theorem predict (e : col (code s) x = col (code s) (x+d)) (z : 0 < x) (l : x < i)
    (b : i+d < len s) (a : (code s).Slide (code s) x d i) :
    ∃ t : Expr, (code s).Slide (code t) x d (i+1) ∧ (code t).Same (code s) (i+d) ∧
      len t = i+d+1 ∧ num s.val i = num t.val (i+d) := by
  obtain ⟨B,m⟩ := move_last a l
  obtain ⟨t,rfl⟩ := (m.ordered (code_order _) (code_order _)).represent
  have u := (code_n t).symm.trans m.width
  exact ⟨t,m.slide,m.pre,u,fixed e m.slide (m.pre.restrict (by omega)) z l.le
    (Nat.lt_succ_self _) (by omega) (by omega)⟩

theorem over_num (e : col (code s) x = col (code s) (x+d)) (z : 0 < x)
    (o : (code s).Over x d i) : (∀ j, x ≤ j → j < i → num s.val j = num s.val (j+d)) ∧
      num s.val i < num s.val (i+d) := by
  have l := o.start
  have b := o.bound_end.trans_eq (code_n _)
  obtain ⟨t,a,p,u,h⟩ := predict e z l b o.prior
  obtain ⟨_,f,g,v⟩ := o.failed
  have r := slide_same a f l.le ((p.trans g.symm).restrict (by omega))
  refine ⟨fun j y w => fixed e o.prior (.refl _ _) z y w (by omega) (by omega),?_⟩
  exact h.trans_lt (num_short p (by omega) b (r.symm.short v))

theorem slide_num (e : col (code s) x = col (code s) (x+d)) (z : 0 < x) (l : x < i)
    (b : i+d < len s) (p : ∀ j, x ≤ j → j < i → num s.val j = num s.val (j+d)) :
    (code s).Slide (code s) x d i := by
  induction i,l using Nat.le_induction with
  | base => exact Failure.start (code_order _) (by intro h k _;rw [e])
  | succ i l ih =>
    obtain ⟨t,a,g,u,h⟩ := predict e z l (by omega) (ih (by omega) (fun j y w => p j y (by omega)))
    have v := h.symm.trans (p i (by omega) (Nat.lt_succ_self i))
    rcases g.tri with c|c|c
    · exact (v.not_lt (num_short g (by omega) (by omega) c)).elim
    · exact a.target (g.column c) (by intro j w;unfold push;split <;> omega)
    exact (v.not_gt (num_short g.symm (by omega) (by omega) c)).elim

theorem num_over (e : col (code s) x = col (code s) (x+d)) (z : 0 < x) (l : x < i)
    (w : 0 < d) (b : i+d < len s) (p : ∀ j, x ≤ j → j < i → num s.val j = num s.val (j+d))
    (v : num s.val i < num s.val (i+d)) : (code s).Over x d i := by
  obtain ⟨t,a,g,u,h⟩ := predict e z l b (slide_num e z l b p)
  exact ⟨w,l,_,a,g,num_cmp g (by omega) b (h.symm.trans_lt v)⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
