import R5ZRaiseImageYCap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
variable {s t : Expr} {i j k n m : ℕ} {g h : Addr} {u v x y d pre : Word} {ds : Blocks}
variable {a b c : Expr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem capped (p : Twin t) (e : Same (code c) (code t) 4) (z : (code c) g 2 j) : g ≤ second := by
  rcases (show 3 ≤ j from lt z).eq_or_lt with rfl|l
  · exact p.cap ((e (by decide : 3 < 4)).mp z)
  by_contra k
  obtain ⟨_,_,w,h,_⟩ := code_order c l (by decide : 2 < 3) z
    (fun f => k (p.cap ((e (by decide : 3 < 4)).mp f)))
  omega

theorem avoids (p : Twin t) (e : Same (code c) (code t) 4) (z : (code c) g i j) :
    (g.map (ν)).map (μ) = g := by
  induction g generalizing i j with
  | sky => rfl
  | tip P q n ih =>
    have k : q ≠ 2 := by
      rintro rfl
      have l := capped p e (root z)
      rcases (loc z).prefix with rfl|b
      · exact next_gap.not_ge (((bare_mono 2).monotone (Nat.zero_le n)).trans l)
      have h := (Addr.permits_iff (Table.pos b)).mp (valid z).2.2
      have u := (e (by decide : 2 < 4)).mp b
      rcases R5ZTreeY.early p.input (lt u) u with rfl|rfl <;> exact Nat.not_lt_zero _ h
    have m : (P.map (ν)).map (μ) = P := by
      rcases (loc z).prefix with rfl|b
      · rfl
      exact ih b
    simp only [Addr.map,m,unshift k]

theorem contained (p : Twin t) (e : Same (code c) (code t) 4) (r : Projection s c) (q : Projection s t)
    (z : (code c) g i j) : (code t) g i j := by
  rcases lt_or_ge j 4 with k|k
  · exact (e k).mp z
  have aux {i} (n : i ≠ 2) (w : (code c) g i j) : (code t) g i j := by
    have v := (r.2 (h:=g.map (ν)) (i:=ν i) (j:=ν j)).mpr
    have h := q.2.mp (v (by rw [unshift n,unshift (by omega : j ≠ 2),avoids p e w];exact w))
    rwa [unshift n,unshift (by omega : j ≠ 2),avoids p e w] at h
  by_cases y : i = 2
  · subst i
    apply (p.same (by omega : 3 ≤ j)).mp
    apply aux (by decide : 1 ≠ 2)
    apply (branch z Nat.one_lt_two le_rfl).mpr
    apply (e (by decide : 2 < 4)).mpr
    have g₀ := (e.loc (by decide : 2 < 4)).mp (loc z)
    have k := capped p e z
    have h := lower p.peak g₀ k
    exact (branch p.peak Nat.one_lt_two k).mp ((p.same (by decide : 3 ≤ 3)).mpr h)
  exact aux y z

theorem pred_le (p : Twin t) (e : Same (code c) (code t) 4) (r : Projection s c) (q : Projection s t) :
    c.val ≤ t.val := by
  have l := r.1.symm.trans q.1
  rcases first_difference (code c) (code t) (len c) with y|⟨i,h,v,b⟩
  · obtain rfl := code_injective (y.eq (code_n _) ((code_n _).trans l.symm));exact le_rfl
  rcases b with z|z
  · exact le_of_lt (short_lex h (by omega) v z : c.val < t.val)
  obtain ⟨_,_,_,f,n,_⟩ := z.witness
  exact (n (contained p e r q f)).elim

theorem first_return (p : Twin t) (e : Same (code a) (code t) 4) (q : (code a).Ins (code s) 3 n) :
    (code s).Return 2 (2+(n+1)) := by
  intro g i l
  have f := e (h:=g) (i:=i) (by decide : 3 < 4)
  unfold col
  rw [show 2+(n+1)=3+n by omega,q.same (by decide : 2 < 3),e (by decide : 2 < 4),
    q.slide.late (bound ((e (by decide : 3 < 4)).mpr p.peak)) le_rfl (by omega : i < 3),f]
  have small {j} (a : (code t) g i j) : g ≤ second := by
    rcases R5ZTreeY.early p.input l a with rfl|rfl;exact gap.le;exact le_rfl
  exact ⟨fun a => (branch p.peak l (small a)).mpr a,fun a => (branch p.peak l (small a)).mp a⟩

theorem first_seven (h : Internal (4 :: (u ++ 7 :: v))) (hi : Above 6 u) :
    4 :: (u ++ 7 :: v) < 4 :: (u ++ raiseY (4 :: (u ++ 7 :: v))) := by
  obtain ⟨k,_,s,t,f,y,p,q⟩ := raw h.1
  obtain ⟨_,s₀,e,l⟩ := h
  obtain rfl := Subtype.ext (e.trans f.symm)
  obtain ⟨a,d,w⟩ := cut_gap e hi
  obtain ⟨x,b,_⟩ := k
  have m : Same (code a) (code t) 4 := code_front (front:=[1,2,4,7]) (tail:=v) (tail':=x) w (y.trans (congrArg _ b))
  have z := first_return p m d
  have r : 2+(u.length+1) < (code s₀).n := by rw [code_n,len,e];simp;omega
  obtain ⟨j,o⟩ := R5Z.Thin.prediction (code_order _) (Nat.succ_pos _) r z
  obtain ⟨c,i,g,z'⟩ := gap_prediction o d
  have less : s₀.val < j.val := by
    refine (le_of_not_gt fun k => ?_).lt_of_ne ?_
    · obtain ⟨_,f⟩ := o.fails.mpr k;exact l le_rfl f
    intro h;have := o.width;rw [code_n,code_n,len,len,h] at this;omega
  have n := o.width
  have pre : j.val.take (3+u.length) = s₀.val.take (3+u.length) := congrArg Subtype.val
    (show Dynamics.take j (3+u.length) = Dynamics.take s₀ (3+u.length) from code_injective (by
      rw [code_take,code_take];exact (o.pre.restrict (by omega)).cuts (by omega) (by omega)))
  have eq : c.val.take 3 = a.val.take 3 := congrArg Subtype.val
    (show Dynamics.take c 3 = Dynamics.take a 3 from code_injective (by
      rw [code_take,code_take];exact (g.restrict (by decide)).cuts i.size d.size))
  have cmp : a.val < c.val := by
    conv at less => lhs;rw [←List.take_append_drop (3+u.length) s₀.val,ins_digits d]
    conv at less => rhs;rw [←List.take_append_drop (3+u.length) j.val,pre,ins_digits i]
    conv => lhs;rw [←List.take_append_drop 3 a.val]
    conv => rhs;rw [←List.take_append_drop 3 c.val,eq]
    rw [R5Z.Thin.lex_left] at less ⊢;exact less
  have result := cmp.trans_le (pred_le p (g.trans m) z' q)
  rw [w,y,R5ZRaisedY.base,R5ZRaisedY.base,R5Z.Thin.lex_left] at result
  exact List.Lex.cons ((R5Z.Thin.lex_left _ _ _).mpr result)
end R5ZRaiseImageY
