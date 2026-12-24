import R5WBlocksCompare

/-! Equality and first differences at aligned origins, without any
semantic assumption on the program for shifting parents. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Geo Second Classical R5KProgram
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {D : Decoder m} {x y j k : N}

theorem shift_strict (s : N) : StrictMono (add R s) := by
  have fn := add_fn R (R.M.K s) R.M.idFn
  intro i t l
  suffices h : ∀ v, i < v → add R s i < add R s v from h t l
  apply induction_num R (((R.M.K i).lt R.M.idFn).imp ((R.M.K _).lt fn))
  · exact fun q => ((zero_le R _).not_gt q).elim
  intro v ih a
  unfold add
  rw [PA.Arithmetic.add_step,lt_next]
  rcases ((lt_next R).mp a).eq_or_lt with e|h
  · rw [e]
  exact (ih h).le

theorem shift_onto (s : N) : ∀ v, s ≤ v → ∃ k, add R s k = v := by
  have fn := add_fn R (R.M.K s) R.M.idFn
  have ad : Ad R.M (fun v => ∃ k, add R s k = v) :=
    R.M.ex (p := fun v k => add R s k = v) (fun hv hk => (fn.comp hk).eq hv)
  apply induction_num R (((R.M.K s).le R.M.idFn).imp ad)
  · intro l; exact ⟨R.zero,((PA.numbers R.toRaw).add_zero _).trans (le_antisymm l (zero_le R s))⟩
  intro v ih a
  rcases a.eq_or_lt with e|l
  · exact ⟨R.zero,((PA.numbers R.toRaw).add_zero _).trans e⟩
  obtain ⟨k,p⟩ := ih ((lt_next R).mp l)
  exact ⟨R.S k,((PA.numbers R.toRaw).add_step _ _).trans (congrArg R.S p)⟩

theorem shift_ge (s : N) : ∀ k, k ≤ add R s k := by
  apply induction_num R (R.M.idFn.le (add_fn R (R.M.K s) R.M.idFn)) (zero_le R _)
  intro i ih
  unfold add
  rw [PA.Arithmetic.add_step,next,lt_next]
  exact ih

abbrev start (x j : N) := roots.pos R len x j
abbrev recAt (x j : N) := roots.record R len x j

theorem begins (h : j < total R x) : Inside R x j (start R x j) ∧
    ∀ i, Inside R x j i → start R x j ≤ i := by
  obtain ⟨l,p,e⟩ := roots.pos_spec R len (x := x) h
  exact ⟨start_in R l p e,fun _ a => before R a e⟩

theorem active_iff (h : j < total R x) : active R (recAt R x j) k ↔
    Inside R x j (add R (start R x j) k) := by
  obtain ⟨_,_,e⟩ := roots.pos_spec R len (x := x) h
  change roots.countFn R (recAt R x j) = j at e
  rw [active,e]
  simp only [recAt,Scan.record,R.left_pair,R.right_pair,start]

theorem equal_not_lt (D : Decoder m) (hx : j < total R x) (hy : j < total R y)
    (e : EqualSlice R x y j) : ¬ OuterLT R D (recAt R x j) (recAt R y j) := by
  have bx := begins R hx
  have by' := begins R hy
  have s := le_antisymm (bx.2 _ ((e.1 _).mpr by'.1)) (by'.2 _ ((e.1 _).mp bx.1))
  rintro ⟨k,_,a,_,d⟩
  rw [active_iff R hy,← s] at a
  have l := (e.1 _).mpr a
  have t := d.resolve_left (not_not.mpr ((active_iff R hx).mpr l))
  unfold start at s
  simp only [ltCol,colAt,recAt,Scan.record,R.left_pair,R.right_pair,← s] at t
  exact (t.resolve_right (fun h => h.1 rfl)).2.1 (e.2 _ l)

theorem no_loop {u : N} (h : Core R D u) {a : N} (l : a ≤ u) :
    ¬W (indexOf D.compare.program) a a := by
  intro e
  obtain ⟨b,⟨v,q⟩,lo⟩ := R.M.least ((R.M.idFn.le (R.M.K u)).and
    (R.relation (indexOf D.compare.program) R.M.idFn R.M.idFn)) ⟨a,l,e⟩
  obtain ⟨i,hi,_,d⟩ := ((h b v).2 b v).mp q
  obtain ⟨j,hj,_,t⟩ := (d.resolve_left hi.ne).2
  have p := (h b v).1.2.1 _ hi
  have s := (h _ (p.le.trans v)).1.2.1 _ hj
  have z := (right_le R _).trans_lt (s.trans p)
  exact z.not_ge (lo _ ⟨z.le.trans v,((t.resolve_left hj.ne).2.resolve_left (lt_irrefl _)).2⟩)

theorem earlier_col {u : N} (h : Core R D u) {a b : N} (l : a ≤ u)
    (lt : First R (EntryLT R D) a b) : EarlierCol R D a b := by
  refine ⟨?_,lt⟩
  rintro rfl
  obtain ⟨i,hi,_,t⟩ := lt
  have s := (right_le R _).trans ((h _ l).1.2.1 _ hi).le
  exact no_loop R h (s.trans l) (((t.resolve_left hi.ne).2.resolve_left (lt_irrefl _)).2)

theorem outer_first (core : Core R D x) (hx : j < total R x) (hy : j < total R y)
    (d : SliceLT R D x y j) : OuterLT R D (recAt R x j) (recAt R y j) := by
  obtain ⟨r,a,p,t⟩ := d
  have bx := begins R hx
  have by' := begins R hy
  have l : start R y j < r := by
    rcases t with u|⟨_,i,hi,_⟩
    · have q := u _ bx.1
      exact (by'.2 _ ((p _ q).1.mp bx.1)).trans_lt q
    apply lt_of_le_of_ne (by'.2 _ a)
    intro e
    have w := (roots.pos_spec R len (x := y) hy).2.1
    change roots.sees R y (start R y j) at w
    rw [e,sees_iff] at w
    exact (zero_le R i).not_gt (hi.trans_eq w)
  have t1 := bx.2 _ ((p _ l).1.mpr by'.1)
  have s := le_antisymm t1 (by'.2 _ ((p _ (t1.trans_lt l)).1.mp bx.1))
  have u : R.right (recAt R x j) = R.right (recAt R y j) := by
    simp only [recAt,Scan.record,R.right_pair]; exact s
  obtain ⟨k,ek⟩ := shift_onto R _ r l.le
  have lk : k < len R y := ((shift_ge R _ k).trans_eq ek).trans_lt a.1
  have pair (i : N) : colAt R (recAt R x j) i = get R x (add R (start R y j) i) ∧
      colAt R (recAt R y j) i = get R y (add R (start R y j) i) := by
    unfold start at s
    simp only [colAt,recAt,Scan.record,R.left_pair,R.right_pair,s,start,and_self]
  refine ⟨k,by simp only [recAt,Scan.record,R.left_pair]; exact lk,(active_iff R hy).mpr (ek.symm ▸ a),?_,?_⟩
  · intro i hi v
    have q := p _ ((shift_strict R _ hi).trans_eq ek)
    rw [active_iff R hx,s]
    exact ⟨q.1.mpr ((active_iff R hy).mp v),.inl ⟨u,by rw [(pair i).1,(pair i).2,q.2]⟩⟩
  rcases t with endx|⟨m,lt⟩
  · left
    rw [active_iff R hx,s,ek]
    exact fun e => lt_irrefl _ (endx _ e)
  right
  refine .inl ⟨u,?_⟩
  rw [(pair k).1,(pair k).2,ek]
  exact earlier_col R core ((core _ le_rfl).1.2.1 _ m.1).le lt

end
end R5WBlocks
