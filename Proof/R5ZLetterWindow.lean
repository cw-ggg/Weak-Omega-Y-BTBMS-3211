import R5ZLetterInterval

/-! 末列窗口内的唯一非精确情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p : ℕ}

theorem Interval.front (g : Interval s t v w x) : Same (code w) (code v) (x+1) :=
  g.initial.trans (g.common g.floor)

theorem Interval.low (g : Interval s t v w x) : (code v).AtMost (code w) (x+1) := by
  rcases g.front.tri with l|l|l
  · exact (g.left_bound (short_lex g.room ((Nat.lt_succ_self _).trans_eq ((code_n _).symm.trans g.floor.width).symm) g.front l)).elim
  · exact l.symm.dom
  exact l.1

theorem Interval.high (g : Interval s t v w x) : (code w).AtMost (code t) (x+1) := by
  rcases g.initial.tri with l|l|l
  · exact l.1
  · exact l.dom
  have q : 0 < len t := by have := g.right;omega
  let a := snoc t q 4
  have e : a.val = t.val ++ [5] := rfl
  have k : Same (code a) (code t) (len t) := code_front e (tail':=[]) (List.append_nil _).symm
  have m : len a = len t+1 := by unfold len;rw [e,List.length_append];rfl
  have y := g.right
  rw [y] at k
  have z : Dynamics.Lex w a := by change Earlier w.val a.val;rw [e];exact g.right_bound
  exact (lex_asymm z (short_lex (by omega) g.room ((k.restrict (Nat.le_succ _)).trans g.initial.symm) (k.symm.short l))).elim

theorem Interval.exact_or (g : Interval s t v w x) :
    t.val <+: w.val ∨ (code w).Short (x+1) (code t) (x+1) (x+1) := by
  rcases g.initial.tri with l|l|l
  · exact .inr l
  · exact .inl (word_prefix (by rw [g.right];exact (g.initial.column l).symm) (by rw [g.right];exact g.room))
  exact (l.not_ge g.high).elim

theorem Interval.extend (g : Interval s t v w x) (u : Strong w) (h : t.val <+: w.val) :
    w = t ∨ ∃ a, w.val = t.val ++ 4 :: a := by
  obtain ⟨a,f⟩ := h
  cases a with
  | nil => exact .inl (Subtype.ext (by simpa using f.symm))
  | cons i a =>
    have d := g.right_bound
    rw [←f,append_iff] at d
    have y : i :: a < [5] := d
    have l : i < 5 := by
      rcases List.cons_lt_cons_iff.mp y with v|⟨_,v⟩
      · exact v
      exact ((show ∀ w : Word, ¬Earlier w [] from fun _ f => by cases f) _ v).elim
    have k : len t < len w := by unfold len;rw [←f];simp
    have v := u.high g.target.wide.le k
    have e := congrArg (List.drop (len t)) f
    rw [List.drop_eq_getElem_cons k] at e
    conv at e => lhs;unfold len;rw [List.drop_left]
    have := (List.cons.inj e).1
    obtain rfl : i = 4 := by omega
    exact .inr ⟨_,f.symm⟩

theorem Interval.peak (g : Interval s t v w x) (b : (code w).Short (x+1) (code t) (x+1) (x+1)) :
    ∃ p, 0 < p ∧ (code s).Peak x G p := by
  obtain ⟨_,p,_,_,m,_,_⟩ := g.floor.lower
  rcases (minG m.bit).eq_or_lt with rfl|l
  · refine ⟨_,?_,m⟩
    by_contra! k
    obtain rfl := Nat.eq_zero_of_le_zero k
    exact g.source.high (by rw [peak_value g.left m];simp)
  obtain rfl := (open_exists g.source).unique (g.large m l) ⟨_,g.floor⟩
  exact (b.not_ge g.low).elim

theorem Interval.low_copy (g : Interval s t v w x) (l : 0 < p) (b : (code s).Peak x G p) :
    Scale.Earlier (col (code w) (p+1)) (col (code w) (x+1)) (x+1) := by
  obtain ⟨_,_,_,_,r,q,f⟩ := g.floor.lower
  obtain ⟨rfl,rfl⟩ := b.unique r
  have d : col b.down x = col b.down p := by
    rw [b.down_same.colEq b.left]
    apply column_eq
    intro h i
    rcases lt_or_ge i p with i'|i'
    · exact b.left_iff i'
    exact ⟨fun y => ((b.right_iff i').mp y).2.not_ge (minG y) |>.elim,fun y => i'.not_gt (lt y) |>.elim⟩
  have c : col q.down (x+1) = col (code w) (p+1) := by
    rw [f.exact (Nat.lt_succ_self _) (l.trans b.left),d,← f.exact (Nat.lt_succ_of_lt b.left) l,
      q.down_same.colEq (Nat.succ_lt_succ b.left),g.front.symm.colEq (Nat.succ_lt_succ b.left)]
  rw [←c]
  exact q.lt_down.trans_dom g.low

theorem above_min {h : Addr} {i j : ℕ} (u : Thin w) (b : (code w) h i j) (d : G < h) : second ≤ h := by
  induction h generalizing i j with
  | sky => exact (Table.pos b rfl).elim
  | tip P q n ih =>
    rcases (loc b).prefix with rfl|v
    · rcases Nat.eq_zero_or_pos q with rfl|l
      · exact (d.ne (u.cross Nat.one_pos (lt (root b)) (root b)).1.symm).elim
      rcases (show 1 ≤ q from l).eq_or_lt with rfl|l
      · exact (bare_mono _).monotone (Nat.zero_le _)
      exact (Addr.tip_left _ l _ _).le
    have y := ih v (d.trans (Addr.tip_lt _ _ _))
    have l := (Addr.permits_iff (Table.pos v)).mp (valid b).2.2
    have a : second < P := y.lt_of_ne (by rintro rfl;exact Nat.not_lt_zero _ l)
    have z : 2 ≤ q := by
      have m := lt v
      by_contra! t
      have b := u.cross (by omega : P.q < 1) (by omega : 1 ≤ q) v
      exact a.not_ge (b.1.le.trans gap.le)
    exact (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) z a n).le

theorem Interval.parent (g : Interval s t v w x) (strong : Strong w) (l : 0 < p) (b : (code s).Peak x G p)
    (z : (code w).Short (x+1) (code t) (x+1) (x+1)) :
    (code w).Child (p+1) (x+1) ∧ Slot (code w) (p+1) (x+1) (some G) := by
  have last : ∀ {k i}, p+1 < i → ¬(code t) k i (x+1) := by
    intro k i y r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨_,a,_⟩ := (g.slide.back (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ (lt r))
      (Scale.Group.last g.slide.strict j) r).2
    exact (Nat.lt_of_succ_lt_succ y).not_ge ((b.high a).2 ((b.high a).1.antisymm (minG a)))
  have off : ∀ {k i}, p+1 < i → ¬(code w) k i (x+1) := by
    intro k i y r
    obtain ⟨_,_,a,_,t,_⟩ := z.1 (lt r) r (last y)
    exact last (y.trans a) t
  obtain ⟨j,k,_,n,y,m⟩ := (g.low_copy l b).witness
  have le : j ≤ p+1 := le_of_not_gt fun t => off t n
  have h : (code w).Touch (p+1) (x+1) := by
    rcases le.eq_or_lt with rfl|a
    · exact touch n
    obtain ⟨i,h,r,v,t,b'⟩ := (code_order w) (Nat.succ_lt_succ b.left) a n y
    exact (b' ((m _ r (v.trans (Nat.succ_lt_succ b.left)) _).mp t)).elim
  have u := g.toExactCopy.peak b
  have v : (code t) second (p+1) (x+1) := u.bit
  have m : ¬(code w) second (p+1) (x+1) := by
    intro r
    apply z.not_ge
    intro i k a d f
    have y := (u.high d).1
    rcases lt_trichotomy i (p+1) with e|rfl|e
    · exact (f ((branch r e y).mpr ((g.initial (Nat.succ_lt_succ b.left)).mpr ((branch v e y).mp d)))).elim
    · exact (f (lower r ((g.initial.loc a).mpr (loc d)) y)).elim
    exact (last e d).elim
  obtain ⟨k,h'⟩ := h
  have z' : ∀ k, (code w) k (p+1) (x+1) → k ≤ G := by
    intro k d
    by_contra! a
    have e : second ≤ k := by
      exact above_min strong.toThin d a
    exact m (lower d ((g.initial.loc (Nat.succ_lt_succ b.left)).mpr (loc v)) e)
  obtain rfl := (z' _ h').antisymm (minG h')
  exact ⟨⟨touch h',fun y ⟨_,v⟩ => off y v⟩,h',z'⟩
end R5Z.Letter
