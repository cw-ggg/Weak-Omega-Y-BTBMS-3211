import R5ZLetterNoFour

/-! 复制父列。中间的每列都在该父之下时，追加父数逐格重写父列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A B : Table} {s t : Expr} {i j p x : ℕ}

def Under (A : Table) (p x : ℕ) := ∀ ⦃j⦄, p < j → j < x → A.Touch p j

theorem under_of_touch (o : A.Ordered) (b : A G p x) : Under A p x := by
  intro j l v
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_contra f
    obtain ⟨i,g,k,a,z,_⟩ := o v l b (fun c => f (touch c))
    obtain ⟨_,r⟩ := ih i a k (a.trans v)
    exact f (touch (Table.trans (lower r (loc b) (minG r)) z (minG z)))

theorem under_source (u : A.Slide B 0 1 x) (k : Under B (p+1) (x+1)) : Under A p x := by
  intro j l v
  obtain ⟨_,y⟩ := k (Nat.succ_lt_succ l) (Nat.succ_lt_succ v)
  obtain ⟨_,h,_⟩ := (u.back v l (Scale.Group.last u.strict p) y).2
  exact touch h

theorem under_copy (h : Under (code s) p (len s)) (k : p < len s) :
    ∃ t : Expr, t.val = s.val ++ [s.val[p]] ∧ col (code t) (len s) = col (code s) p := by
  let v := Dynamics.take s (p+1)
  have l : len v = p+1 := List.length_take.trans (min_eq_left k)
  have a : (code v).Same (code s) (p+1) := by unfold v;rw [code_take];exact take_same _ _
  obtain ⟨B,m,f⟩ := Ins.build (a.symm.restrict (Nat.le_succ _)) (d:=len s-p)
    (by rw [code_n];omega) (by rw [code_n,l];omega)
  have z : p + (len s-p) = len s := Nat.add_sub_of_le k.le
  have o : B.Ordered := by
    apply m.paste_ordered (code_order _)
    · rw [take_eq f (by rw [m.width,code_n,l];omega) ((code_n _).trans z.symm)]
      exact code_order _
    intro j t y b r w
    rw [take_n] at b;rw [code_n,l] at w
    have eq : t = p := by omega
    subst t
    rcases y.eq_or_lt with rfl|u
    · intro g i e d n
      exact (n (take_bit.mpr ⟨by omega,(f (by omega : p < p + (len s-p))).mpr
        ((a (Nat.lt_succ_self _)).mp d)⟩)).elim
    obtain ⟨g,v⟩ := h u (by omega)
    exact allows_touch (touch (take_bit.mpr ⟨by omega,(f (by omega : j < p + (len s-p))).mpr v⟩)) le_rfl _ _
  obtain ⟨t,rfl⟩ := o.represent
  rw [z] at f
  have e := ins_digits m
  rw [z] at e
  have c : Dynamics.take t (len s) = s := code_injective (by
    rw [code_take];exact take_eq f (by rw [m.width,code_n,l];omega) (code_n _))
  refine ⟨t,?_,?_⟩
  · have y : t.val.take (len s) = s.val := congrArg Subtype.val c
    change t.val.drop (len s) = (s.val.take (p+1)).drop p at e
    rw [List.take_succ_eq_append_getElem k,List.drop_append_of_le_length (by rw [List.length_take,min_eq_left k.le])] at e
    simpa [y,e,List.drop_take] using (List.take_append_drop (len s) t.val).symm
  apply column_eq
  intro g i
  rcases lt_or_ge i p with b|b
  · have e := m.early_bit (t:=p) (k:=g) b
    rw [push_at,z] at e;exact e.trans (a (Nat.lt_succ_self _))
  exact ⟨fun y => (m.free b ((lt y).trans_eq z.symm) z.le y).elim,fun y => (b.not_gt (lt y)).elim⟩
end R5Z.Letter
