import R5SeriesFigureZeroPower

/-! 局部底行连通的指标均有一个真实的右乘 ω 上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Global.Level (Slice)
open R5Global.Power (down real_down pre)
open R5Global.Exponents (Shift)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K j n a x : ℕ} {A B C : Table} {h : Addr} {u v : GeneratedExpr} {z t : Cut}

def Space (K : ℕ) (B : Table) := ∃ A : Table, Slice K A ∧ A.n = B.n+1 ∧ A.take B.n = B ∧ A.Peak B.n G 2

theorem grow (v : Slice K A) (w : A.n = B.n+1) (e : A.take B.n = B)
    (g : A G 2 B.n) : Space K B := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨h,a,p⟩ := (split_last A B.n).resolve_left (fun b => b g)
    have u := (v.cross (by decide : 0 < 1)).active p le_rfl g
    by_cases t : h = G ∧ a = 2
    · obtain ⟨rfl,rfl⟩ := t;exact ⟨_,v,w,e,p⟩
    have c : Slice K p.down := ⟨real_down v.real w p,by rw [pre p (u.trans p.left.le),v.base],
      down v.attached p u⟩
    apply ih _ (p.desc w) c p.down_n ((pre p le_rfl).trans e)
    rcases u.eq_or_lt with rfl|u
    · have l : A G 0 2 := (v.attached le_rfl (by decide) le_rfl (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩
      exact p.edge_iff.mpr ⟨Loc.of_bit l,(minG p.bit).lt_of_ne (fun y => t ⟨y.symm,rfl⟩)⟩
    exact (p.left_iff u).mpr ((Table.branch p.bit u (minG p.bit)).mp g)

theorem longer (v : Slice K A) (w : B.n < A.n) (e : A.take B.n = B) (g : A G 2 B.n) : Space K B :=
  grow (Shift.cut v (by have := Table.lt g;omega : 2 ≤ B.n+1))
    (by rw [take_n,min_eq_left w]) (by rw [take_take _ (Nat.le_succ _),e])
    (take_bit.mpr ⟨Nat.lt_succ_self _,g⟩)

theorem enter (c : Slice K A) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a)
    (b : Linked B 2 B.n) (e : (term p n).take B.n = B) (y : x < B.n) : Space K B := by
  have z : B.n ≤ (term p n).n := by have t := congrArg Table.n e;rw [take_n] at t;omega
  have link (i : ℕ) (s : 2 < i) (r : i < B.n) : term p n G 2 i := by
    have t := b s r;rw [← e] at t;exact (take_bit.mp t).2
  have u : Linked A 2 x := fun ⦃i⦄ s r => (term_pre p n r).mp (link _ s (r.trans y))
  have h := p.left
  have d : B.n < (term p (n+1)).n := z.trans_lt (by rw [term_n,term_n];exact border_strict h (Nat.lt_succ_self _))
  have k : (term p (n+1)).take B.n = B := by
    rw [← term_head p n,take_take _ (by rwa [term_n] at z)] at e;exact e
  apply longer (Shift.term_slice c w p l _) d k
  rcases l.eq_or_lt with rfl|l
  · have a := link x h y
    rw [← term_head p n] at a
    have s := first_link p le_rfl h (take_bit.mp a).2 le_rfl
    exact links p (by decide) s u _ (h.trans y) d
  obtain ⟨i,t,r,f⟩ := inherited p l (l.trans (h.trans y)) (d.trans_eq (term_n p _))
  exact (f (Nat.lt_succ_self _)).mpr (u t r)

theorem trace (q : Short K (raw v z)) (b : Linked (board v) 2 (board v).n)
    (c : Slice K A) (l : R z ≤ wt 2 A) : A.take (board v).n = board v ∨ Space K (board v) := by
  induction A using (wf 2).induction with
  | h A ih =>
    rcases l.eq_or_lt with e|l
    · obtain ⟨u,rfl⟩ := c.real
      obtain rfl := identified c q.1 e.symm;exact .inl (take_long le_rfl)
    obtain ⟨T,k,r⟩ : ∃ T, Edge 2 T A ∧ R z ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have d : Slice K T := by
      cases k with
      | take _ h => exact Shift.cut c h
      | copy w p s a b => rw [term_eq p a b];exact Shift.term_slice c w p s _
    rcases ih T k d r with e|e
    · cases k with
      | take w h =>
        have m := congrArg Table.n e;rw [take_n,take_n] at m
        rw [take_take _ (by omega)] at e;exact .inl e
      | copy w p s a g =>
        rw [term_eq p a g] at e
        rcases le_or_gt (board v).n _ with t|t
        · rw [term_cut _ _ t] at e;exact .inl e
        exact .inr (enter c w p s b e t)
    exact .inr e

theorem space (q : Short K (raw v z)) (b : Linked (board v) 2 (board v).n) : Space K (board v) := by
  obtain ⟨_,_,y,x,a,h⟩ := Gate.cofinal ((Nest.rank_lt _ _).mpr q.2)
  have m := eq_level a.shape
  have c : Slice K (board y) := ⟨⟨_,rfl⟩,m.base,m.attached⟩
  rcases trace q b c (h.le.trans_eq m.fixed.eq.symm) with e|e
  · have l : (board v).n < (board y).n := by
      by_contra! g
      rw [take_long g] at e
      exact h.ne (((slice q).2.1.symm.trans (congrArg (wt 2) e.symm)).trans m.fixed.eq)
    exact longer c l e (m.linked (slice q).2.2 l)
  exact e

end
end R5Series.Figure.Gate.Zero
