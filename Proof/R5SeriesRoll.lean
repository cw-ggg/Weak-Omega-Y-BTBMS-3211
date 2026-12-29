import R5SeriesStamp

/-! 复制时平移公开双头与闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Grid
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Layer (After)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {e r x n a i j k d : ℕ} {h g : Addr}

structure Roll (A B : Table) (a d : ℕ) : Prop where
  base : 2 < a
  length : B.n = A.n + d
  move : Slide A B a d A.n


theorem roll (p : A.Peak x h a) (z : 2 < a) (n : ℕ) :
    Roll (term p n) (term p (n+1)) a (x-a) :=
  ⟨z,by rw [term_n,term_n,border,border,Nat.succ_mul];omega,periodic p n⟩

theorem Roll.pre (t : Roll A B a d) (_l : a ≤ e) (w : e ≤ A.n) :
    Roll (A.take e) (B.take (e+d)) a d := by
  have s := t.length
  refine ⟨t.base,by rw [take_n,take_n];omega,?_⟩
  · rw [take_n,min_eq_left w]
    apply (((t.move.restrict w).source (take_same _ _))).target (take_same _ _).symm
    intro j r;unfold push;split <;> omega

theorem Roll.carry (t : Roll A B a d) (l : a ≤ j) (w : j < A.n)
    (s : h.size ≤ a) (b : A h i j) : B h (push a d i) (j+d) := by
  have q := t.move.carry w b
  rw [push_right l,map_left (valid b) s] at q;exact q

theorem Roll.back (t : Roll A B a d) (l : a < j) (w : j < A.n)
    (b : B h i (j+d)) : ∃ k g, A g k j ∧ Group (push a d) k i ∧ h ≤ g.map (push a d) := by
  rw [← push_right l.le] at b
  obtain ⟨k,u,o⟩ := Span.push_range l (lt b)
  obtain ⟨_,g,c,e⟩ := t.move.back w u o b
  exact ⟨_,g,c,o,e⟩

theorem Roll.stamp {m : ℕ} (t : Roll A B a d) (l : a < e) (c : Cross B 2 1) (s : Stamp A e r m) :
    Stamp B (e+d) (push a d r) (push a d m) := by
  have z := t.base
  have w := bound s.low
  have f := t.move.strict.monotone
  refine ⟨s.root.trans t.move.strict.le_apply, f s.order,
    t.carry l.le w (by change 1 ≤ a;omega) s.low,t.carry l.le w (by change 3 ≤ a;omega) s.high,?_⟩
  intro h i b
  obtain ⟨k,g,v,o,u⟩ := t.back l w b
  rcases s.limit v with ⟨rfl,y⟩|⟨rfl,y⟩
  · rw [map_left (valid v) (show G.size ≤ a by change 1 ≤ a;omega)] at u
    exact .inl ⟨u.antisymm (minG b),o.cap.trans (f y)⟩
  rw [map_left (valid v) (show H.size ≤ a by change 3 ≤ a;omega)] at u
  rcases dichotomy c (by omega) b u with rfl|rfl
  · exact .inl ⟨rfl,o.cap.trans (f (y.trans s.order))⟩
  exact .inr ⟨rfl,o.cap.trans (f y)⟩

theorem Roll.after (t : Roll A B a d) (l : a < e) (p : After A e r) :
    After B (e+d) (push a d r) := by
  have z := t.base
  have y := t.length
  have h := p.root
  have s := p.early
  have u := t.move
  refine ⟨by unfold push;split <;> omega,by unfold push;split <;> omega,?_,?_⟩
  · intro j m n
    have k := t.carry (show a ≤ j-d by omega) (show j-d < A.n by omega)
      (by change 1 ≤ a;omega) (p.site (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at k;exact k
  intro g i j m n b
  have k := bound b
  obtain ⟨q,h,f,o,c⟩ := t.back (show a < j-d by omega) (show j-d < A.n by omega)
    (show B g i (j-d+d) by rw [Nat.sub_add_cancel (by omega)];exact b)
  have v : q < e := by
    rcases o.push_cases with u|u
    · rw [u] at m;unfold push at m;split at m <;> omega
    omega
  obtain ⟨rfl,d'⟩ := p.limit v (by omega) f
  rw [map_left (valid f) (by change 1 ≤ a;omega)] at c
  exact ⟨c.antisymm (minG b),o.cap.trans (t.move.strict.monotone d')⟩

end
end R5Series.Grid
