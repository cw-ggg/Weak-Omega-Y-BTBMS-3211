import R5ZStableEntryYDomain
import R5ZFeeRelativeResult
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Failure R5Z.Outer
open R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZTreeY R5ZZoneYRun
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j : ℕ} {w : Letter.Word} {A : Table}

/-- 直接孩子在第二行结尾的两种数值。 -/
theorem second_digit (a : Input s) (c : (code s).Child 2 x)
    (p : (code s).Peak x secondRow 2) : num s.val x = 7 := by
  have b : x < len s := p.bound.trans_eq (code_n _)
  have l := c.path.lt
  have k : (code s).Child 1 2 := ⟨touch (Fee.relative a.first).second.bit,
    fun _ t => by have := t.lt;omega⟩
  let u := Dynamics.take s (x+1)
  have g : Same (code u) (code s) (x+1) := by unfold u;rw [code_take];exact take_same _ _
  have z : len u = x+1 := List.length_take.trans (min_eq_left b)
  have y := bad_digit z (a.strong.take (by omega) b)
    (p.transport (g.symm (Nat.lt_succ_self _))) (c.change g (Nat.lt_succ_self _)) (k.change g (by omega))
  obtain ⟨_,r⟩ := a.strong.start
  rw [same_num g z.ge b (Nat.lt_succ_self _),same_num g z.ge b (by omega : 2 < x+1),
    same_num g z.ge b (by omega : 1 < x+1),a.four,show num s.val 1 = 2 by rw [r];rfl] at y
  exact y

theorem direct_public (a : Input s) (r : Direct (code s) 2 x) (k : 7 < num s.val x) :
    (code s) publicRow 2 x := by
  have c : (code s).Child 2 x := ⟨r.1,fun y t => y.not_ge (r.2 t)⟩
  have l := c.path.lt
  have b : x < len s := c.path.bound.trans_eq (code_n _)
  have d := linked a l b
  have z := Fee.relative a.first
  obtain ⟨h,i,p⟩ := (split_last (code s) x).resolve_left (fun n => n d)
  have le := r.2 (touch p.bit)
  rcases lt_or_ge secondRow h with t|t
  · have := (z.at_public (code_order _) p.bit t).2
    obtain rfl : i = 2 := by omega
    exact z.active (code_order _) (.inl rfl) p.bit t
  rcases z.low (code_order _) p.bit t with rfl|rfl
  · obtain rfl : i = 2 := le_antisymm le ((p.high d).2 rfl)
    let u := Dynamics.take s (x+1)
    have g : Same (code u) (code s) (x+1) := by unfold u;rw [code_take];exact take_same _ _
    have e : len u = x+1 := List.length_take.trans (min_eq_left b)
    have y := low_digit e (p.transport (g.symm (Nat.lt_succ_self _)))
    rw [same_num g e.ge b (Nat.lt_succ_self _),same_num g e.ge b (by omega : 2 < x+1),a.four] at y
    omega
  have lo : 1 ≤ i := (loc p.bit).root
  rcases le.eq_or_lt with rfl|u
  · exact (k.ne' (second_digit a c p)).elim
  obtain rfl : i = 1 := by omega
  have := R5ZRaiseGridY.bad_one a p c
  rw [a.four] at this;omega

/-- 实际根孩子最初两行都付给 2，之后也没有别的实父。 -/
theorem root_rows (z : Anchors A) (o : A.Ordered) (p : A publicRow 2 x) (r : Direct A 2 x) :
    pathOf A x = [2] ∧ positionOf A x = 1 ∧
    FeeStar.rows A x = (ground,2) :: (secondRow,2) :: (FeeStar.rows A x).drop 2 ∧
    (publicRow,2) ∈ (FeeStar.rows A x).drop 2 ∧ ∀ t ∈ (FeeStar.rows A x).drop 2, t.2 = 2 := by
  have b := Table.lower p (Table.dest z.second.bit) public_lt.le
  have u := (z.chain o p ⟨b,fun ⦃_⦄ e => r.2 (touch e)⟩).2
  rw [path_root] at u
  refine ⟨u,by rw [positionOf,u];rfl,?_,?_⟩
  · obtain ⟨i,j,e⟩ := z.two o p
    have k := e
    rw [←z.remove o p] at e
    have g := (mem_rows.mp (show (ground,i) ∈ FeeStar.rows A x by rw [k];simp))
    have h := (mem_rows.mp (show (secondRow,j) ∈ FeeStar.rows A x by rw [k];simp))
    change Pays (col A x) ground i at g
    change Pays (col A x) secondRow j at h
    rw [le_antisymm (r.2 (touch g.1)) (g.2 (Table.lower p (Table.dest (Table.trans z.first.bit z.second.bit first_lt.le)) (first_lt.trans public_lt).le)),
      le_antisymm (r.2 (touch h.1)) (h.2 b)] at e
    exact e
  rw [z.remove o p]
  refine ⟨List.mem_filter.mpr ⟨mem_rows.mpr ⟨p,fun ⦃_⦄ y => r.2 (touch y)⟩,
    decide_eq_true public_lt⟩,?_⟩
  intro t m
  obtain ⟨e,h⟩ := List.mem_filter.mp m
  have q := (mem_rows.mp e).1
  exact le_antisymm (r.2 (touch q)) (z.at_public o q (of_decide_eq_true h)).2

end R5ZStableEntryY
