import R5WHistoryPaths
import R5WModelReviewCut

/-! The last consumed head determines the whole query. Physical parent
numbers in a cell are one-based. Zero denotes exhaustion. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WChanges
open R5WCode R5WInternal R5WHistory OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) {s t k a m i j q : N}

abbrev query (s t k : N) := args R s t (get R s t) (R.S k)

/-- Unlike `ConditionA`, this also checks the last query with no head left. -/
def Full (x : N) := ∀ n < len R (index R x),
  let s := R.right (get R (index R x) n)
  ∀ t < len R s, ∀ k < len R (get R s t), Correct R (query R s t k) t

theorem full_pr : Raw.PRPred (fun A x => Full A x) := by
  have u := Raw.PR.id.left
  have v := Raw.PR.id.right
  have s := (get_pr (index_pr.comp u) v).right
  have c := get_pr (s.comp u) v
  have a := args_pr (s.comp u.left) u.right (c.comp u) v.succ
  refine ((((correct_pr a u.right).allBound (len_pr c)).allBound (len_pr s)).allBound
    (len_pr index_pr)).of_iff ?_
  intro M _ _ Y B x
  simp only [Full,query,B.left_pair,B.right_pair]

def audit (n : Nat) : Extra n where
  check A x := Full A x
  pr := full_pr
  std _ _ _ _ _ _ _ _ := correct_std _ _

variable {R}

theorem Full.atRow {x b : N} (h : Full R x) (u : Listed R x b s) (l : t < len R s)
    (p : Parent R (get R s t) k m) : Correct R (query R s t k) t := by
  obtain ⟨v,w,e⟩ := u
  have y := h v w
  simp only [e,R.right_pair] at y
  exact y t l k p.1

theorem bound (c : Correct R a t) (it : i < t) (qt : q < t) (r : Reaches R a i q) : q ≤ i :=
  (c.via it qt (fun _ _ _ _ => Iff.rfl)).mp r _ ((R.M.K q).le R.M.idFn)
    le_rfl fun _ _ _ h _ d => d.trans h.le

theorem append (c : Correct R a t) (mt : m < t) (it : i < t) (r : Reaches R a m i)
    (lt : j < i) (h : reply R a i = R.S j) : Reaches R a m j := by
  have jt := lt.trans it
  exact (c.via mt it (fun _ _ _ _ => Iff.rfl)).mp r _ (mark_ad R a j)
    ((c i it j jt).mpr (.inr ⟨j,lt,h,(c j jt j jt).mpr (.inl rfl)⟩))
    fun u ut v vu e p => (c u ut j jt).mpr (.inr ⟨v,vu,e,p⟩)

theorem after (row : CheckRow R s t (get R s t)) (p : Parent R (get R s t) k m)
    (y : Parent R (get R s t) (R.S k) q) : q < t ∧ Reaches R (query R s t k) m q := by
  obtain ⟨b,bt,f,⟨_,z,_,w,d⟩,_⟩ := row.2.2 _ y.1
  obtain rfl : b = q := R.succ_injective (f.2.symm.trans y.2)
  rcases d with h|⟨l,_,e,v⟩
  · have u : R.zero < R.S k := by rw [R.s,R.M.lt_next_iff,R.z]; exact R.M.zero _
    exact (u.ne' h.1).elim
  obtain rfl := R.succ_injective e
  obtain rfl : z = m := R.succ_injective (v.2.symm.trans p.2)
  exact ⟨bt,w⟩

/-- A prefix of the response path, stopped strictly before a live target. -/
def OnRoute (R : RawModel W) (a t m y i : N) :=
  i < t ∧ Reaches R a m i ∧ ∀ q, y = R.S q → q < i ∧ Reaches R a i q

theorem start (c : Correct R (query R s t k) t) (row : CheckRow R s t (get R s t))
    (p : Parent R (get R s t) k m) (y : Answer R (get R s t) (R.S k) q)
    (drop : q ≠ R.S m) : OnRoute R (query R s t k) t m q m := by
  obtain ⟨z,mt,h,_⟩ := row.2.2 _ p.1
  obtain rfl : z = m := R.succ_injective (h.2.symm.trans p.2)
  refine ⟨mt,(c _ mt _ mt).mpr (.inl rfl),?_⟩
  intro j e
  obtain ⟨jt,w⟩ := after row p ((y.parent _).mp e)
  exact ⟨(bound c mt jt w).lt_of_ne (fun f => drop (f ▸ e)),w⟩

theorem follow (c : Correct R a t) (mt : m < t) (r : OnRoute R a t m q i)
    (lower : ∀ z, reply R a i = R.S z → z < i) (miss : reply R a i ≠ q) :
    ∃ j < i, reply R a i = R.S j ∧ OnRoute R a t m q j := by
  have path (z) (e : q = R.S z) : ∃ j < i, reply R a i = R.S j ∧ Reaches R a j z := by
    obtain ⟨zi,h⟩ := r.2.2 _ e
    exact ((c i r.1 z (zi.trans r.1)).mp h).resolve_left zi.ne'
  obtain ⟨y,lt,step⟩ : ∃ y < i, reply R a i = R.S y := by
    rcases R.cases_num q with e|⟨z,e⟩
    · rcases R.cases_num (reply R a i) with b|⟨u,b⟩
      · exact (miss (b.trans e.symm)).elim
      exact ⟨u,lower _ b,b⟩
    obtain ⟨u,l,b,_⟩ := path _ e
    exact ⟨u,l,b⟩
  refine ⟨y,lt,step,lt.trans r.1,append c mt r.1 r.2.1 lt step,?_⟩
  intro z e
  obtain ⟨u,_,b,h⟩ := path z e
  obtain rfl : u = y := R.succ_injective (b.symm.trans step)
  refine ⟨(bound c (lt.trans r.1) ((r.2.2 _ e).1.trans r.1) h).lt_of_ne ?_,h⟩
  exact fun f => miss (step.trans ((congrArg R.S f.symm).trans e.symm))
end
end R5WChanges
