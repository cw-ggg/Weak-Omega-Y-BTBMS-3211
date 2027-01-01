import R5ZRaiseHighYConstruct
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRaiseHighY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY R5ZRaisedInsideY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

def Shortest (s : Expr) (d : ℕ) := ∀ ⦃r i l⦄, 2 ≤ r → (code s).Over r l i → d ≤ l

theorem shortest (h : ¬ Failure.Local (code s) 2) :
    ∃ r d i, 2 ≤ r ∧ (code s).Over r d i ∧ Shortest s d := by
  classical
  have p : ∃ d r i, 2 ≤ r ∧ (code s).Over r d i := by
    by_contra! k;exact h (fun ⦃r d i⦄ m => k d r i m)
  obtain ⟨r,i,v,y⟩ := Nat.find_spec p
  exact ⟨r,_,i,v,y,fun ⦃_ _ _⦄ h u => Nat.find_min' p ⟨_,_,h,u⟩⟩

theorem split_at {A : Table} {L : ℕ} (v : A.Over r (d+L) j) (k : 0 < d) (l : 0 < L)
    (g : ∀ i, ¬A.Over r d i) (h : ∀ i, ¬A.Over (r+d) L i) (q : A.Slide A (r+d) L (r+d+1)) : False := by
  have prop : ∀ i, r ≤ i → i < j → A.Slide A (r+d) L (i+d+1) := by
    intro i m
    induction i,m using Nat.le_induction with
    | base => exact fun _ => q
    | succ i m ih =>
      intro t
      exact (Failure.factor_step (Nat.le_add_right r d) le_rfl (by omega : r < i+1)
        (v.prior.restrict t) (.refl _ _) (Agree.refl _ _).dom
        (by rw [Nat.succ_add i];exact ih (by omega)) k l (g _) (h _)).1
  have y := v.start
  have a : A.Slide A (r+d) L (j+d) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_add i];exact prop i (by omega) (by omega)
  obtain ⟨B,p,m,b⟩ := v.failed
  rw [← Nat.add_assoc] at m b
  exact b.2 ((Failure.factor_step (Nat.le_add_right r d) le_rfl y p m b.1 a k l (g _) (h _)).2.match_col
    (Nat.lt_succ_self _) _)

theorem no_split (a : 2 ≤ r) (y : (code s).Over r d i) (h : Shortest s d)
    (l : r < x) (k : x < r+d) (q : (code s).Return x (r+d)) : False := by
  apply split_at (A:=code s) (r:=r) (d:=x-r) (L:=r+d-x) (j:=i) _ (by omega) (by omega)
  · intro j u;have := h a u;omega
  · intro j u;have := h (by omega : 2 ≤ r+(x-r)) u;omega
  · rw [Nat.add_sub_of_le l.le];apply Failure.start (code_order _);rwa [Nat.add_sub_of_le k.le]
  rwa [show x-r+(r+d-x)=d by omega]

/-- 同胞之间删去首块。最短失败不能越过下一个同胞首位。 -/
theorem gap_safe (y : (code s).Over r d i) (h : Shortest s d) (l : 2 ≤ r)
    (f : (code s).Free r k) (m : 0 < k) (u : k ≤ d) (e : num s.val r = num s.val (r+k))
    (cmp : s.val.drop (r+k) ≤ s.val.drop r) : False := by
  have end₀ := y.bound_end;rw [code_n] at end₀
  have z := y.start
  obtain ⟨A,p⟩ := f.omit (by rw [code_n];omega)
  obtain ⟨t,rfl⟩ := (p.ordered (code_order _)).represent
  have w := p.width;rw [code_n,code_n] at w
  have digit : num t.val r = num s.val (r+k) := by
    have eq := congrArg List.head? (ins_digits p)
    rw [List.head?_drop,List.head?_drop] at eq;rw [num,num,eq]
  have c : Same (code s) (code t) (r+1) := by
    rcases p.same.tri with a|a|a
    · have := num_short p.same (by omega) (by omega) a;omega
    · exact p.same.column a
    have := num_short p.same.symm (by omega) (by omega) a;omega
  rcases u.eq_or_lt with rfl|u
  · obtain ⟨X,a,q,bad⟩ := y.failed
    obtain ⟨pr,v⟩ := Slide.reflect_lt a (p.restricts _) z q bad
    have lt : s.val < t.val := short_lex (by omega) (by omega) pr v
    have eq : s.val.take r = t.val.take r := congrArg Subtype.val
      (show Dynamics.take s r = Dynamics.take t r from code_injective (by
        rw [code_take,code_take];exact p.same.cuts (by rw [code_n];omega) p.size))
    rw [←List.take_append_drop r s.val,←List.take_append_drop r t.val,eq,R5Z.Thin.lex_left,←ins_digits p] at lt
    exact cmp.not_gt lt
  apply no_split l y h (by omega : r < r+k) (by omega)
  intro g j v
  rcases lt_or_ge j r with a|a
  · exact (p.slide.late (by rw [code_n];omega : r < (code t).n) le_rfl a).trans
      (((c (Nat.lt_succ_self _)).symm).trans (R5Z.Thin.over_return y a))
  exact iff_of_false (f a v le_rfl) (f a v (by omega))
end R5ZRaiseHighY
