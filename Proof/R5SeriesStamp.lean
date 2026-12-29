import R5SeriesSeven

/-! 同时移动两层父号的公开列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Grid
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
open Layer (EndPoint After)
noncomputable section
abbrev H := bare 2 0

theorem GH : G < H := Addr.tip_left _ (by decide : 0 < 2) _ _

structure Stamp (A : Table) (e r m : ℕ) : Prop where
  root : 2 ≤ m
  order : m ≤ r
  low : A G r e
  high : A H m e
  limit : ∀ {h i}, A h i e → h = G ∧ i ≤ r ∨ h = H ∧ i ≤ m

variable {A B : Table} {e r x n a i j k d m : ℕ} {h g : Addr}

theorem Stamp.peak (s : Stamp A e r m) : A.Peak e H m := by
  refine ⟨s.high,?_⟩
  intro g i l
  rcases s.limit l with ⟨rfl,_⟩|⟨rfl,v⟩
  · exact ⟨GH.le,fun f => (GH.ne f).elim⟩
  exact ⟨le_rfl,fun _ => v⟩

theorem Stamp.same (s : Stamp A e r m) (u : ∀ {g i}, A g i e ↔ B g i e) : Stamp B e r m :=
  ⟨s.root,s.order,u.mp s.low,u.mp s.high,fun b => s.limit (u.mpr b)⟩

theorem Stamp.basic (s : Stamp A e r 2) : EndPoint A e r := by
  refine ⟨s.peak,s.order,(s.peak.right_iff s.order).mpr ⟨s.low,GH⟩,?_⟩
  intro g i l t
  obtain ⟨v,b⟩ := (s.peak.right_iff l).mp t
  exact (s.limit v).resolve_right fun e => b.ne e.1

theorem Stamp.of_basic (p : EndPoint A e r) (c : Cross A 2 1) : Stamp A e r 2 := by
  refine ⟨le_rfl,p.lower,((p.mark.right_iff p.lower).mp p.site).1,p.mark.bit,?_⟩
  intro g i t
  rcases lt_or_ge i 2 with h|h
  · exact .inl ⟨(c h p.mark.left.le t).1,h.le.trans p.lower⟩
  rcases (p.mark.high t).1.eq_or_lt with b|b
  · exact .inr ⟨b,(p.mark.high t).2 b⟩
  exact .inl (p.bound h ((p.mark.right_iff h).mpr ⟨t,b⟩))

theorem dichotomy (c : Cross A 2 1) (w : 2 ≤ j) (s : A h i j) (b : h ≤ H) : h = G ∨ h = H := by
  induction h generalizing i j with
  | sky => exact ((pos s) rfl).elim
  | tip P q k ih =>
    rcases lt_or_ge q 2 with l|l
    · exact .inl (c l w (root s)).1
    rcases (loc s).prefix with rfl|p
    · have e : H ≤ Addr.sky.tip q k := by
        rcases l.eq_or_lt with rfl|u
        · exact (bare_mono _).monotone (Nat.zero_le k)
        exact (Addr.tip_left _ u _ _).le
      exact .inr (b.antisymm e)
    have z := (valid s).2.2
    rcases l.eq_or_lt with rfl|u
    · rw [(c (lt p) le_rfl p).1] at z;exact (Nat.not_lt_zero _ z).elim
    have m : P ≤ H := le_of_not_gt fun v => b.not_gt (Addr.lt_tip
      (show H.Valid from (Loc.head 2 0 A).valid) u v k)
    rcases ih l p m with rfl|rfl <;> exact (Nat.not_lt_zero _ z).elim

theorem Stamp.reduce (q : Stamp A x r a) (s : Stamp A a i m) : Stamp q.peak.down x r m := by
  have b := lt s.high
  refine ⟨s.root,b.le.trans q.order,(q.peak.lower_iff GH).mpr q.low,
    (q.peak.left_iff b).mpr s.high,?_⟩
  intro h j f
  rcases lt_or_ge j a with l|l
  · rcases s.limit ((q.peak.left_iff l).mp f) with ⟨rfl,_⟩|y
    · exact .inl ⟨rfl,l.le.trans q.order⟩
    exact .inr y
  obtain ⟨v,z⟩ := (q.peak.right_iff l).mp f
  exact .inl ((q.limit v).resolve_right fun e => z.ne e.1)

theorem Stamp.pop (p : A.Peak x G a) (s : Stamp A a i m) : Stamp p.down x i m := by
  refine ⟨s.root,s.order,(p.left_iff (lt s.low)).mpr s.low,(p.left_iff (lt s.high)).mpr s.high,?_⟩
  intro h j f
  rcases lt_or_ge j a with l|l
  · exact s.limit ((p.left_iff l).mp f)
  obtain ⟨v,z⟩ := (p.right_iff l).mp f
  exact (z.not_ge (minG v)).elim

end
end R5Series.Grid
