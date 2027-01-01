import R5ZRenameYExit
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRenameY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun
variable {A B X : Table} {r i x m n b j e d k : ℕ}

/-- 跨空档时，源尚未进入空档，可消去宽度。 -/
theorem reduce_gap (p : Ins A B m n) (s : r+d ≥ m) (l : i < m) (y : B.Over r (d+n) i) :
    A.Over r d i := by
  have h := y.start
  have e : push m n ∘ push r d = push r (d+n) := by
    funext j;simp only [Function.comp_apply,push];split_ifs <;> omega
  obtain ⟨X,f,a,q⟩ := y.failed
  have g : Span A X (push m n ∘ push r d) (i+1) := by
    rw [e];exact f.source (p.same.symm.restrict l)
  have u : Span A B (push m n ∘ push r d) i := by
    rw [e];exact y.prior.source (p.same.symm.restrict l.le)
  have t := (p.restricts (i+d+1)).cancel_right u (by intro j b;unfold push;split <;> omega)
  obtain ⟨C,z⟩ := move_last t h
  have w : Span C X (push m n) (push r d i) := by
    rw [push_right h.le]
    apply ((p.restricts (i+d)).source z.pre).target a.symm
    intro j b;unfold push;split <;> omega
  have b := z.slide.cancel_point g w (Single.push h d) (by rw [push_right h.le];exact Single.push (by omega) _)
  rw [push_right h.le] at b
  rw [←Nat.add_assoc] at a q
  exact ⟨by omega,h,C,z.slide,z.pre,(Slide.reflect_lt b (p.restricts _) (by omega) a q).2⟩

theorem grow_gap (p : Ins A B m n) (s : r+d ≥ m) (l : i < m) (y : A.Over r d i) :
    B.Over r (d+n) i := by
  have h := y.start
  have e : push m n ∘ push r d = push r (d+n) := by
    funext j;simp only [Function.comp_apply,push];split_ifs <;> omega
  obtain ⟨C,z⟩ := move_last y.prior h
  obtain ⟨X,t,a,q⟩ := y.failed
  have u := slide_same z.slide t h.le ((z.pre.trans a.symm).restrict (by omega))
  have v := u.symm.short q
  obtain ⟨D,b,g⟩ := Ins.build (p.same.trans (z.pre.symm.restrict (by omega)))
    (d:=n) (by have := p.size;have := p.width;omega) (by have := z.width;omega)
  have eq := b.cmp p g z.pre (by omega)
  have bad := Slide.strict_lt (b.restricts _) (p.restricts _) (by omega : m < i+d) eq v
  have j := z.slide.join (b.restricts (i+d+1)) (by intro j l;unfold push;split <;> omega)
  rw [e] at j
  rw [Nat.add_assoc] at eq bad
  exact ⟨by have := y.width;omega,h,D,j.source (p.same.restrict l),eq,bad⟩

variable {s t : Expr} {pre l w : Word}

/-- 弱区保留首位，删去余位。退出后不会再引用这些位置。 -/
theorem gap (eq : t.val = (pre ++ (m+1) :: l) ++ w) (h : Above m l)
    (q : R5ZZoneYRun.Stop m w) (y : s.val = (pre ++ [m+1]) ++ w) :
    Ins (code s) (code t) (pre.length+1) l.length := by
  let c := pre ++ (m+1)::l
  have n : c.length = pre.length+1+l.length := by simp [c];omega
  have a : c.length ≤ len t := by rw [len,eq];simp [c]
  have free : (code t).Free (pre.length+1) l.length := by
    intro g i j b d e bit
    rw [←n] at d e
    have u : c.length < len t := e.trans_lt ((bound bit).trans_eq (code_n _))
    have low : R5Series.Figure.Affine.num t.val c.length ≤ m := by
      cases w with
      | nil => rw [len,eq,List.append_nil] at u;exact (lt_irrefl _ u).elim
      | cons y w => rw [at_append eq];exact q _ rfl
    apply no_touch t d e _ (touch bit)
    apply low.trans
    rw [val_num (d.trans_le a)]
    have o : t.val[i]'(d.trans_le a) ∈ c.drop (pre.length+1) := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨i-(pre.length+1),by omega,?_⟩
      simp only [Nat.add_sub_of_le b]
      exact (show c <+: t.val from ⟨w,eq.symm⟩).getElem d
    have f : c.drop (pre.length+1) = l := by unfold c;rw [←List.drop_drop,List.drop_left];rfl
    rw [f] at o;exact (h _ o).le
  obtain ⟨C,p⟩ := free.omit (by rw [code_n,←n];exact a)
  obtain ⟨v,rfl⟩ := (p.ordered (code_order _)).represent
  have u : v = s := by
    have e := p.size;rw [code_n] at e
    have k : Dynamics.take t (pre.length+1) = Dynamics.take v (pre.length+1) := code_injective (by
      rw [code_take,code_take];exact p.same.cuts (by rw [code_n];omega) p.size)
    have head : v.val.take (pre.length+1) = pre ++ [m+1] := by
      rw [←show t.val.take (pre.length+1) = v.val.take (pre.length+1) from congrArg Subtype.val k,eq,
        List.append_assoc,show pre.length+1 = (pre ++ [m+1]).length by simp]
      simpa using (List.take_left (l₁:=pre ++ [m+1]) (l₂:=l ++ w))
    apply Subtype.ext
    rw [←List.take_append_drop (pre.length+1) v.val,head,←ins_digits p,←n,y,eq]
    rw [show ((pre ++ (m+1)::l) ++ w).drop c.length = w from List.drop_left]
  rwa [←u]

end R5ZRenameY
