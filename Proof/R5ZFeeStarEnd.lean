import R5ZFeeStarLow
/-! 试片的末位不给未来借价。片内末低位若换同胞，则用真实紧后发出。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i n j : ℕ} {g h H : Addr}
  {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {R : Sheet α} {T : Sheet β} {f : α → β}
local notation "μ" => push q d

theorem no_next (a : A.n = x+1) (i : ℕ) : ¬ A.BelowCol i (x+1) := by
  rintro ⟨_,e⟩;exact (Table.bound e).ne a.symm

theorem no_borrow (a : A.n = x+1) (b : i < x) (t : A.BelowCol i x) (e : h.q < i)
    (R : Sheet α) : R.settleLow A x h = pureFee 0 := by
  rw [Sheet.settleLow,cover_same e (.inr t)]
  cases y : cover A h.q i with
  | none => rfl
  | some j =>
    have z := (cover_some.mp y).2
    have k : j ≤ i := z.elim Eq.le (fun p => p.left.le)
    have m : ¬ (j = x ∨ Inside A j (x+1)) := by
      rintro (rfl|rfl|w)
      · omega
      · omega
      exact no_next a _ w
    have s : ¬ Direct A h.q (x+1) := fun w => no_next a _ w.1
    simp only [m,s,if_false]

theorem next_inside (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (u : q < x) (l : x ≤ q+d) (e : q ≤ i) (v : i ≤ x) :
    Inside B (i+d) (x+d+1) ↔ Inside A i (x+1) := by
  rw [Inside,Inside,or_iff_right (show i+d ≠ x+d+1 by omega),or_iff_right (show i ≠ x+1 by omega)]
  rcases l.eq_or_lt with rfl|t
  · exact iff_of_false (no_next b _) (no_next a _)
  have k := below w.slide (by omega : x+1 < q+d+1) (by omega) i
  rwa [push_right e,show x+1+d=x+d+1 by omega] at k

theorem Sources.settle (p : Sources R T f A q d) (w : Window A B q d g)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (c : CopyAt A B q d x) (l : x ≤ q+d)
    (v : h ≠ .sky) (f' : h.Valid) (z : h.deg = 0) :
    T.settleLow B (x+d) (h.map (μ)) = letter f (R.settleLow A x h) := by
  have u := c.root.left
  rcases lt_or_ge h.q q with e|e
  · rw [map_left f' (by rw [Addr.size_eq v];exact e)]
    rcases l.eq_or_lt with rfl|t
    · rw [no_borrow b c.moved.left c.moved (e.trans w.last.earlier),
        no_borrow a u c.root e,p.rename.pure]
    have m := w.site (by omega : q < x+1) t
    have n := (below_shift w.slide (by omega : q < x+1) (by omega)).mp m
    rw [show x+1+d=x+d+1 by omega] at m
    have y := (show B.BelowCol q (q+d) from ⟨_,w.top.bit⟩)
    rw [T.settle_live e (.inr (y.trans c.moved)) (.inr (y.trans m)),
      R.settle_live e (.inr c.root) (.inr n),p.early w e]
  have k := Nat.lt_succ_of_le l
  rw [Sheet.settleLow,Sheet.settleLow,Addr.q_map v]
  cases m : cover A h.q x with
  | none =>
    rw [cover_none.mpr (mt (below w.slide k u h.q).mp (cover_none.mp m))]
    exact (p.rename.pure _).symm
  | some i =>
    obtain ⟨r,t⟩ := cover_some.mp m
    have y := e.trans_lt r.1.left
    have j : i ≤ x := t.elim Eq.le (fun u => u.left.le)
    have o := j.trans_lt k
    have s : Inside B (i+d) (x+d) := by
      rcases t with rfl|t
      · exact .inl rfl
      have g' := (below w.slide k u i).mpr t
      rw [push_right y.le] at g';exact .inr g'
    rw [cover_some.mpr ⟨(direct w.slide o y _).mpr r,s⟩]
    have nx := next_inside w a b u l y.le j
    simp only
    have m' : (i+d = x+d ∨ Inside B (i+d) (x+d+1)) ↔ i = x ∨ Inside A i (x+1) := by
      rw [Nat.add_right_cancel_iff,nx]
    by_cases rem : i = x ∨ Inside A i (x+1)
    · rw [if_pos (m'.mpr rem),if_pos rem]
      exact p.late w.slide o r y v z
    rw [if_neg (mt m'.mp rem),if_neg rem]
    rcases l.eq_or_lt with rfl|t
    · rw [if_neg (fun w => no_next b _ w.1),if_neg (fun w => no_next a _ w.1),p.rename.pure]
    have lt : x+1 < q+d+1 := by omega
    have lo : q < x+1 := by omega
    rw [show x+d+1=x+1+d by omega]
    by_cases l' : Direct A h.q (x+1)
    · rw [if_pos ((direct w.slide lt lo _).mpr l'),if_pos l']
      exact p.late w.slide lt l' lo v z
    rw [if_neg (mt (direct w.slide lt lo _).mp l'),if_neg l',p.rename.pure]
end R5Z.Failure.FeeStar
