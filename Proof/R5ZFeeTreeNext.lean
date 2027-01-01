import R5ZFeeTreeCompare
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

theorem step (o : A.Ordered) (l : x < y) (b : y < A.n) (e : col A x = col A y) :
    endpoint A x ≤ y ∧ col A x = col A (endpoint A x) := by
  have r := block o (l.trans b)
  have u := r.nonempty
  have atEnd : ∀ ⦃h i⦄, A h i (endpoint A x) → i < x := by
    intro h i z
    by_contra! t
    have f : A.BelowCol x (endpoint A x) := by
      rcases t.eq_or_lt with rfl|t
      · exact ⟨h,z⟩
      exact ((r.span i).mpr ⟨t,Table.lt z⟩).trans ⟨_,z⟩
    exact lt_irrefl _ ((r.span _).mp f).2
  have m : endpoint A x ≤ y := by
    by_contra! k
    obtain ⟨g,t⟩ := (r.span y).mpr ⟨l,k⟩
    have z : col A x g x := by rw [e];exact t
    exact lt_irrefl _ (Table.lt z)
  refine ⟨m,?_⟩
  rcases m.eq_or_lt with v|v
  · rwa [v]
  have p := o v
  rw [←e] at p
  have f : Dom (col A x) (col A (endpoint A x)) x := by
    intro i h a t z
    obtain ⟨j,g,d,_,q,y⟩ := p (a.trans u) t z
    exact ⟨j,g,d,atEnd q,q,y⟩
  have eq := f.antisymm (o u)
  exact column_eq fun _ _ => ⟨fun t => (eq (Table.lt t)).mp t,fun t => (eq (atEnd t)).mpr t⟩

theorem at_stop (l : x < len s) (b : endpoint (code s) x < len s)
    (h : num s.val x = num s.val (endpoint (code s) x)) :
    col (code s) x = col (code s) (endpoint (code s) x) := by
  have r := block (code_order _) (l.trans_eq (code_n _).symm)
  obtain ⟨t,e,w,q,c⟩ := repeat_at (fun ⦃j⦄ a t => (r.span j).mpr ⟨a,t⟩) r.nonempty b
  rw [←c]
  rcases e.tri with a|a|a
  · exact ((q.trans h).not_lt (num_short e (by omega) b a)).elim
  · exact (e.column a).colEq (Nat.lt_succ_self _)
  exact ((q.trans h).not_gt (num_short e.symm b (by omega) a)).elim

def Neighbors (s : Expr) : Prop := ∀ ⦃x⦄, 2 ≤ x → x < len s →
    let y := endpoint (code s) x
    y < len s → num s.val x = num s.val y → tree s y ≤ tree s x

theorem chain {x : ℕ} (n : Neighbors s) (a : 2 ≤ x) (l : x < y) (b : y < len s)
    (e : col (code s) x = col (code s) y) : tree s y ≤ tree s x := by
  obtain ⟨v,c⟩ := step (code_order _) l (b.trans_eq (code_n _).symm) e
  have u := (inside (l.trans b)).1
  have v' := v.trans_lt b
  have f : num s.val x = num s.val (endpoint (code s) x) := by
    obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le u.le
    rw [g] at c v' ⊢
    exact equal_root c (by omega) v'
  have h := n a (l.trans b) v' f
  rcases v.eq_or_lt with k|k
  · rwa [←k]
  exact (chain n (a.trans u.le) k b (c.symm.trans e)).trans h
termination_by y-x

theorem criterion : TreeOrder (code s) ↔ Neighbors s := by
  rw [← closed_iff (code_order _)]
  constructor
  · intro c x a l _ b h
    have e := at_stop l b h
    have u := (inside l).1
    obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le u.le
    change endpoint (code s) x < len s at b
    change tree s (endpoint (code s) x) ≤ _
    rw [g] at u b e ⊢
    by_contra! t
    obtain ⟨i,y,w⟩ := witness e (by omega) (by omega) b t
    exact c a e y w
  intro n x d i a e y w
  exact (chain n a (by have := w.width;omega) ((over_root w).2.trans_eq (code_n _)) e).not_gt
    (grows e (by omega) y w)

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
