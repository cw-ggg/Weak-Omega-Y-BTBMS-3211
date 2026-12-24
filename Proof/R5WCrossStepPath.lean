import R5WTerminalWindow

/-! 实体步保留源森林和整个规范步迹。跨层时检查离开母层所经的列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WCrossStep
open OneY.PairPTO.ACA Geo R5WInternal R5WBranches R5WPool R5WBlocks R5WFreeze
open R5WTerminal (Span)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z y w i j k n u v : N}

def inner (x n u i : N) := R.pair x (R.pair x (R.pair n (R.pair u i)))
def depth (z : N) := if R.right z < len R (R.left z) then R.zero else R.left (R.right (R.right z))
def trail (z : N) := if R.right z < len R (R.left z) then R.zero else R.left (R.right (R.right (R.right z)))
abbrev tick (z i : N) := node R (trail R z) i

def Valid (z : N) := len R (R.left z) ≤ R.left z ∧ col R z < len R (word R z) ∧
  (R.right z < len R (R.left z) ∨ R.left (R.right z) = R.left z ∧ R.zero < depth R z ∧
    Walk R (R.left z) (trail R z) (depth R z) ∧ R.right (tick R z (depth R z)) = R.zero ∧
    Minimal R (trail R z) (depth R z))

def Flat (z y : N) := depth R z = depth R y ∧ trail R z = trail R y ∧
  word R z = word R y ∧ R5WBranches.base R z = R5WBranches.base R y

def Gate (z j : N) := col R z ≤ j ∧ j < len R (word R z) ∧ Span R z j

def Deep (z y : N) := depth R z < depth R y ∧ (∀ i < depth R z, tick R z i = tick R y i) ∧
  Gate R z (R.left (R.right (tick R y (depth R z)))) ∧ phys R z < R5WBranches.base R y

def Below (z y : N) := Valid R z ∧ Valid R y ∧ R.left z = R.left y ∧
  ((Flat R z y ∧ col R z < col R y ∧ Span R z (col R y)) ∨ Deep R z y)

def Step (z y : N) := Below R z y ∧ Reply R (row R y) (phys R z)

theorem Below.lt (h : Below R z y) : phys R z < phys R y := by
  rcases h.2.2.2 with ⟨f,l,_⟩|t
  · change add R (R5WBranches.base R z) _ < add R (R5WBranches.base R y) _
    rw [f.2.2.2]; exact shift_strict R _ l
  exact t.2.2.2.trans_le (base_le R _ _)

theorem Below.trans (a : Below R z y) (b : Below R y w) : Below R z w := by
  refine ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,?_⟩
  rcases a.2.2.2 with ⟨f,l,s⟩|p
  · rcases b.2.2.2 with ⟨g,m,t⟩|q
    · exact .inl ⟨⟨f.1.trans g.1,f.2.1.trans g.2.1,f.2.2.1.trans g.2.2.1,f.2.2.2.trans g.2.2.2⟩,
        l.trans m,R5WTerminal.join R l f.2.2 s t⟩
    right
    refine ⟨f.1.trans_lt q.1,fun i h => ?_,?_,(Below.lt R a).trans q.2.2.2⟩
    · rw [tick,f.2.1]; exact q.2.1 _ (f.1 ▸ h)
    rw [f.1]
    exact ⟨l.le.trans q.2.2.1.1,by rw [f.2.2.1];exact q.2.2.1.2.1,
      R5WTerminal.join R l f.2.2 s q.2.2.1.2.2⟩
  have eq (i) (l : i < depth R y) : tick R y i = tick R w i := by
    rcases b.2.2.2 with ⟨f,_⟩|q
    · rw [tick,tick,f.2.1]
    exact q.2.1 _ l
  right
  refine ⟨?_,fun i h => (p.2.1 _ h).trans (eq _ (h.trans p.1)),?_,?_⟩
  · exact p.1.trans_le (b.2.2.2.elim (fun t => t.1.1.le) (fun t => t.1.le))
  · rw [← eq _ p.1];exact p.2.2.1
  rcases b.2.2.2 with ⟨f,_⟩|q
  · exact p.2.2.2.trans_eq f.2.2.2
  exact (Below.lt R a).trans q.2.2.2

theorem no_old_step (q : Reply R (row R y) (phys R z)) (l : phys R z < R5WBranches.base R y)
    (w : N) : ¬ R5WFreeze.Step R w y := by
  intro h
  have e : phys R w = phys R z := by
    rcases h.2.2.2.2 with ⟨a,c⟩|⟨a,c⟩ <;> rcases q with ⟨b,d⟩|⟨b,d⟩
    · exact first_eq R c d
    · contradiction
    · contradiction
    exact first_eq R c d
  have b : R5WBranches.base R y = R5WBranches.base R w := by
    rw [R5WBranches.base,h.2.2.1,R5WPool.bottom,site,R.left_pair,R.right_pair]
  rw [← e,b] at l
  exact (base_le R _ _).not_gt l

theorem not_top (h : len R x ≤ x) (t : N) : ¬ R.pair x t < len R x := by
  have l := R.left_le x t
  rw [R.less] at l
  exact (h.trans (not_lt.mp l)).not_gt

theorem valid_inner (h : len R x ≤ x) (p : R.zero < n) (a : Walk R x u n)
    (b : R.right (node R u n) = R.zero) (c : Minimal R u n) (l : i < len R (R.left (node R u n))) :
    Valid R (inner R x n u i) := by
  simp only [Valid,inner,tick,depth,trail,word,col,loc_inner R h,layer,site,R.left_pair,R.right_pair,
    if_neg (not_top R h _)]
  exact ⟨h,l,.inr ⟨trivial,p,a,b,c⟩⟩

theorem of_occurs (h : len R (R.left z) ≤ R.left z) (a : R5WBlocks.Occurs R z) : Valid R z := by
  rcases a with c|⟨e,m⟩
  · refine ⟨h,?_,.inl c.1⟩
    simp only [word,col,loc,if_pos c.1,layer,site,R.left_pair,R.right_pair];exact c.1
  have t := not_top R h (R.right (R.right z))
  have f : R.pair (R.left z) (R.right (R.right z)) = R.right z := by rw [← e,R.pair_unpair]
  rw [f] at t
  refine ⟨h,?_,.inr ⟨e,?_⟩⟩
  · simp only [word,col,loc,if_neg t,layer,site,R.left_pair,R.right_pair];exact m.2.2.2.2.1
  simp only [tick,depth,trail,if_neg t]
  exact ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1⟩

theorem Valid.walk (a : Valid R z) : ∃ u, Walk R (R.left z) u (depth R z) ∧
    (∀ i < depth R z, tick R z i = node R u i) ∧ word R z = R.left (node R u (depth R z)) ∧
    R5WBranches.base R z = level R u (depth R z) := by
  by_cases h : R.right z < len R (R.left z)
  · obtain ⟨u,b,_⟩ := R.append R.zero R.zero (R.pair (R.left z) R.zero)
    have e : R.left (node R u R.zero) = R.left z := by rw [node,b,R.left_pair]
    simp only [depth,if_pos h,word,R5WBranches.base,loc,layer,R5WPool.bottom,site,R.left_pair,R.right_pair]
    exact ⟨u,⟨e,fun _ l => ((zero_le R _).not_gt l).elim⟩,fun _ l => ((zero_le R _).not_gt l).elim,
      e.symm,(level_zero R _).symm⟩
  refine ⟨_,(a.2.2.resolve_left h).2.2.1,fun _ _ => rfl,?_,?_⟩ <;>
    simp only [word,R5WBranches.base,loc,layer,R5WPool.bottom,site,depth,trail,if_neg h,R.left_pair,R.right_pair]

theorem level_eq (e : ∀ i < n, node R u i = node R v i) : level R u n = level R v n := by
  have fn (s) : Fn R.M (level R s) := by
    unfold level;rw [R.p];exact (number_fn R levels_pr).comp ((R.M.K s).pair R.M.idFn)
  suffices ∀ k, k ≤ n → level R u k = level R v k from this n le_rfl
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp ((fn u).eq (fn v)))
  · intro _;rw [level_zero,level_zero]
  intro i ih h
  have l := (R5WBlocks.next R).mp h
  rw [level_step,level_step,ih l.le,e i l]

def height (z j : N) := R.right (get R (row R z) j)

/-- 在母根的第 j 个附高内选任意有效列 k，保留规范路径。 -/
theorem enter (a : Valid R z) (t : j < len R (row R z)) (l : k < len R (height R z j)) :
    ∃ y, Below R z y ∧ word R y = height R z j ∧ R5WBranches.base R y = R.S (phys R z) ∧
      col R y = k ∧ depth R y = R.S (depth R z) ∧
      tick R y (depth R z) = R.pair (word R z) (R.pair (col R z) j) := by
  obtain ⟨u,walk,pre,eq,lev⟩ := Valid.walk R a
  have b := a.2.1
  unfold row at t
  rw [eq] at b t
  obtain ⟨v,w,keep,mid,last⟩ := extend R walk b t
  let d := depth R z
  obtain ⟨s,atEnd,old⟩ := R.append v (R.S d) (R.pair (R.left (node R v (R.S d))) R.zero)
  obtain ⟨r,m,e⟩ := canonical R s (R.S d)
  have agree (i) (h : i ≤ d) : node R r i = node R v i :=
    (e i ((lt_next R).mpr h).le).trans (old _ (by rw [R.less];exact (lt_next R).mpr h))
  have endpt : node R r (R.S d) = R.pair (R.left (node R v (R.S d))) R.zero :=
    (e _ le_rfl).trans atEnd
  have wordEq : R.left (node R r (R.S d)) = height R z j := by
    rw [endpt,R.left_pair,last,height,row,eq]
  have walk' : Walk R (R.left z) r (R.S d) := by
    refine ⟨by rw [agree _ (zero_le R d)];exact w.1,?_⟩
    intro i h
    rw [agree _ ((lt_next R).mp h)]
    rcases ((R5WBlocks.next R).mpr h).eq_or_lt with q|q
    · have p := w.2 _ h
      simp only [Link,q,endpt,R.left_pair] at p ⊢; exact p
    rw [agree _ ((lt_next R).mp q)];exact w.2 _ h
  have nz := (lt_next R).mpr (zero_le R d)
  have val := valid_inner R a.1 nz walk' (by rw [endpt,R.right_pair]) m (wordEq.symm ▸ l :
    k < len R (R.left (node R r (R.S d))))
  have mid' : node R r d = R.pair (word R z) (R.pair (col R z) j) := by rw [agree _ le_rfl,mid,← eq]
  have pre' (i) (h : i < d) : node R r i = node R u i := (agree i h.le).trans (keep i h)
  have baseEq : level R r (R.S d) = R.S (phys R z) := by
    rw [level_step,level_eq R pre',mid',R.right_pair,R.left_pair,← lev]
  refine ⟨_,⟨a,val,?_,.inr ?_⟩,?_⟩
  · rw [inner,R.left_pair]
  · simp only [Deep,tick,depth,trail,inner,R5WBranches.base,R5WPool.bottom,loc_inner R a.1,site,
      R.left_pair,R.right_pair,if_neg (not_top R a.1 _)]
    change d < R.S d ∧ (∀ i < d, tick R z i = node R r i) ∧
      Gate R z (R.left (R.right (node R r d))) ∧ phys R z < level R r (R.S d)
    rw [mid',R.right_pair,R.left_pair,baseEq]
    exact ⟨(lt_next R).mpr le_rfl,fun i h => (pre _ h).trans (pre' _ h).symm,
      ⟨le_rfl,a.2.1,fun _ h p => (p.not_ge ((lt_next R).mp h)).elim⟩,(lt_next R).mpr le_rfl⟩
  simp only [tick,word,col,layer,depth,trail,inner,R5WBranches.base,R5WPool.bottom,loc_inner R a.1,site,
    R.left_pair,R.right_pair,if_neg (not_top R a.1 _)]
  exact ⟨wordEq,baseEq,trivial,rfl,mid'⟩
end
end R5WCrossStep
