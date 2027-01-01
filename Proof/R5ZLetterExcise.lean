import R5ZLetterPrimitive

/-! 删去完全不再使用的区间，转交返回并逐字还原。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {A B : Table} {s t : Expr} {m d a k L : ℕ}

theorem ins_return (p : Ins A B m d) (v : m ≤ a) (r : A.Return a (a+L)) :
    B.Return (a+d) (a+d+L) := by
  rw [show a+d+L = a+L+d by omega,← push_right (v.trans (Nat.le_add_right _ _)),← push_right v]
  intro g i l
  constructor
  · intro t
    obtain ⟨h,j,rfl,rfl,z⟩ := p.old t
    exact p.rel.mpr ((r (p.slide.strict.lt_iff_lt.mp l)).mp z)
  intro t
  obtain ⟨h,j,rfl,rfl,z⟩ := p.old t
  exact p.rel.mpr ((r (p.slide.strict.lt_iff_lt.mp l)).mpr z)

theorem ins_over (p : Ins A B m d) (o : B.Ordered) (v : m ≤ a) (r : A.Over a L k) :
    B.Over (a+d) L (k+d) := by
  have z := r.start
  have l := r.width
  have w := r.bound_end
  have b := p.width
  obtain ⟨C,t⟩ := move_last r.prior z
  obtain ⟨D,y,f,q⟩ := r.failed
  have c := slide_same t.slide y z.le ((t.pre.trans f.symm).restrict (by omega))
  have h := c.symm.short q
  have g := t.width
  obtain ⟨X,u,e⟩ := Ins.build (p.same.trans (t.pre.symm.restrict (by omega)))
    (d:=d) (by omega) (by omega)
  have eq := u.cmp p e t.pre (by omega)
  have cmp := Slide.strict_lt (u.restricts _) (p.restricts _) (by omega : m < k+L) eq h
  have start := Failure.start o (ins_return p v (show A.Return a (a+L) from
    fun ⦃_ _⦄ i => (r.prior.late z le_rfl i).symm))
  have st := start.target eq.symm (by intro i h;unfold push;split <;> omega)
  have joint := t.slide.join (u.restricts (k+L+1)) (by intro i h;unfold push;split <;> omega)
  rw [commute v] at joint
  have lin := (linear_shift m d).sub v
  have p' := (p.restricts (k+1)).cancel_tail joint lin
    (by rw [push_right v];exact linear_shift _ _) z.le (by rw [push_right v];exact st)
  rw [push_right (v.trans z.le)] at p'
  exact ⟨l,by omega,X,p',by rw [show k+d+L=k+L+d by omega];exact eq,
    by rw [show k+d+L=k+L+d by omega];exact cmp⟩

theorem ins_local (p : Ins A B m d) (o : B.Ordered) (v : Failure.Local B (m+d)) :
    Failure.Local A m := fun ⦃_ _ _⦄ l b => v (Nat.add_le_add_right l d) (ins_over p o l b)

theorem ins_digits (p : Ins (code s) (code t) m d) : t.val.drop (m+d) = s.val.drop m := by
  induction s using (InvImage.wf code Table.wellFounded.transGen).induction generalizing t with
  | h s ih =>
    have a := p.size
    have w := p.width
    rw [code_n,code_n] at w
    rw [code_n] at a
    rcases a.eq_or_lt with e|e
    · rw [List.drop_eq_nil_of_le (by change len t ≤ m+d;omega),List.drop_eq_nil_of_le e.ge]
    obtain ⟨i,b⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len s ≠ 0)
    have j : len t = i+d+1 := by omega
    have l : m ≤ i := by omega
    have y : m ≤ (s.val.take i).length := by rw [List.length_take];unfold len at b;omega
    have z : m+d ≤ (t.val.take (i+d)).length := by rw [List.length_take];unfold len at j;omega
    rcases split_last (code s) i with f|⟨g,k,r⟩
    · have h := p.trim l (by rw [code_n];omega)
      rw [←code_take,←code_take] at h
      have a' := ih _ (show Table.Desc (code (Dynamics.take s i)) (code s) by
        rw [code_take];exact desc_take (by rw [code_n];omega)) h
      change (t.val.take (i+d)).drop _ = (s.val.take i).drop _ at a'
      rw [R5Global.last_blank b f,R5Global.last_blank j (p.blank l f),
        List.drop_append_of_le_length z,List.drop_append_of_le_length y,a']
    obtain ⟨s',u,c,f,g⟩ := R5Global.last_peak b r
    obtain ⟨t',v,k,r',t'⟩ := R5Global.last_peak j (p.peak l r)
    have h := p.down l r
    rw [c,k] at h
    have a' := ih _ (show Table.Desc (code s') (code s) by rw [← c];exact r.desc ((code_n _).trans b)) h
    rw [f,r',List.drop_append_of_le_length z,List.drop_append_of_le_length y] at a'
    have eq : v = u := by simpa using congrArg List.getLast? a'
    subst v
    rw [g,t',List.drop_append_of_le_length z,List.drop_append_of_le_length y,List.append_cancel_right a']
end R5Z.Letter
