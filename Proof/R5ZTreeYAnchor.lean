import R5ZTreeYShift
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 任意可见父数加二处恰好在 1 支付次行，在更晚位置只付最低行。 -/
theorem plus_two_last (b : Input s) (w : len s = x+1) (k : 2 ≤ a) (l : a < x)
    (u : ∀ i, a < i → i < x → num s.val a < num s.val i)
    (vis : ∀ i, 2 ≤ i → (code s).Touch i x → (code s) second 1 i)
    (m : num s.val x = num s.val a + 2) : (code s).Peak x second 1 := by
  have z := under_digits (s:=s) l (by omega) (by
    intro i t r;rcases r.eq_or_lt with rfl|r
    · omega
    exact u _ t r)
  obtain ⟨h,i,p⟩ := (split_last _ _).resolve_left (by
    obtain ⟨_,y⟩ := z;exact fun e => e y)
  obtain ⟨t,v,r,f,g⟩ := Figure.Affine.reduce w p
  have c : Same (code t) (code s) x := by rw [r];exact p.down_same
  have e : t.val.take x = s.val.take x := congrArg Subtype.val (show Dynamics.take t x = Dynamics.take s x from
    code_injective (by rw [code_take,code_take];exact c.cuts (by rw [code_n];omega) (by rw [code_n];omega)))
  have thin : Letter.Thin t := by
    obtain ⟨o,r₀⟩ := b.strong.start
    obtain ⟨n,y⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
    have shape : s.val.take x = 1 :: 2 :: o.take n := by rw [y,r₀];rfl
    refine ⟨⟨_,by rw [snip v,e,shape];rfl⟩,?_⟩
    rw [snip v,e,shape,List.cons_append,List.tail_cons]
    have d : 1 ∉ o := by have := b.strong.tail;rw [r₀,List.tail_cons] at this;exact fun h => this (.tail _ h)
    simp [show 1 ∉ o.take n from fun h => d (List.mem_of_mem_take h),show 1 ≠ num t.val x by
      have j := b.strong.high k (by omega : a < len s)
      rw [←val_num (by omega : a < len s)] at j;omega]
  have p' := weak_peak (s:=t) l (by omega) (by
    intro j a₁ y;rw [f _ l,f _ y];exact u _ a₁ y) (by rw [f _ l];omega) thin (by omega)
  rw [r] at p'
  have j : i < 2 := by
    by_contra! hi
    have y := vis i hi (touch p.bit)
    exact gap.not_ge (p'.high ((p.left_iff (show 1 < i by omega)).mpr y)).1
  rcases early b j p.bit with rfl|rfl
  · have t := low_digit w p
    have ia : i ≤ a := by omega
    have : a ≤ i := by obtain ⟨_,u⟩ := z;exact (p.high u).2 ((p.high u).1.antisymm (minG u))
    obtain rfl := ia.antisymm this;omega
  have : i = 1 := by
    by_contra h;exact gap.ne (b.strong.cross (by omega : i < 1) (by omega : 1 ≤ x) p.bit).1.symm
  rwa [this] at p
end R5ZTreeY
