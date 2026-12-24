import R5WLetterRowsData
/-! 沿首切母记录原路径进入一格附高。最后一级保留整层，列号单独存放。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WLetterRows
open OneY.PairPTO.ACA Geo Second Function
open R5WInternal R5WBlocks R5WHistory R5WPool R5WBranches R5WFreeze
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {u v n z p i b : N}

def depth (z : N) := if R.right z < len R (R.left z) then R.zero else R.left (R.right (R.right z))
def trace (z : N) := R.left (R.right (R.right (R.right z)))
def height (z i : N) := R.right (get R (R5WFreeze.row R z) i)
def inside (x n v j : N) := R.pair x (R.pair x (R.pair n (R.pair v j)))

def Frame (z i v : N) :=
  let n := depth R z
  Walk R (R.left z) v (R.S n) ∧ Minimal R v (R.S n) ∧
  (∀ k < n, node R v k = node R (trace R z) k) ∧
  node R v n = R.pair (word R z) (R.pair (col R z) i) ∧
  node R v (R.S n) = R.pair (height R z i) R.zero ∧
  level R v (R.S n) = R.S (phys R z)

theorem level_same (e : ∀ k < n, node R v k = node R u k) : level R v n = level R u n := by
  have t (w : N) : Fn R.M (level R w) := by
    unfold level
    rw [R.p]
    exact (number_fn R levels_pr).comp ((R.M.K _).pair R.M.idFn)
  suffices h : ∀ k, k ≤ n → level R v k = level R u k from h n le_rfl
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp ((t v).eq (t u)))
  · intro;rw [level_zero,level_zero]
  intro k ih l
  have lt := (R5WBlocks.next R).mp l
  rw [level_step,level_step,e _ lt,ih lt.le]

theorem finish (w : Walk R z u n) : ∃ v, Walk R z v n ∧ Minimal R v n ∧
    (∀ k < n, node R v k = node R u k) ∧ node R v n = R.pair (R.left (node R u n)) R.zero := by
  obtain ⟨s,b,d⟩ := R.append u n (R.pair (R.left (node R u n)) R.zero)
  obtain ⟨v,m,e⟩ := canonical R s n
  have agree (k) (l : k < n) : node R v k = node R u k :=
    (e k l.le).trans (d k (by rw [R.less]; exact l))
  have last : node R v n = R.pair (R.left (node R u n)) R.zero := (e n le_rfl).trans b
  have word (k) (l : k ≤ n) : R.left (node R v k) = R.left (node R u k) := by
    rcases l.eq_or_lt with rfl|h
    · rw [last,R.left_pair]
    rw [agree _ h]
  refine ⟨v,⟨(word _ (zero_le R n)).trans w.1,?_⟩,m,agree,last⟩
  intro k l
  simp only [Link,agree _ l,word _ ((R5WBlocks.next R).mpr l)]
  exact w.2 k l

theorem frame_of_walk (w : Walk R (R.left z) u (depth R z))
    (e : ∀ k < depth R z, node R u k = node R (trace R z) k)
    (a : R.left (node R u (depth R z)) = word R z) (b : level R u (depth R z) = base R z)
    (l : col R z < len R (word R z)) (h : i < len R (R5WFreeze.row R z)) : ∃ v, Frame R z i v := by
  let n := depth R z
  obtain ⟨t,d,agree,mid,last⟩ := R5WBlocks.extend R (i := col R z) (j := i) w
    (by rw [a];exact l) (by rw [a];exact h)
  obtain ⟨v,f,m,q,r⟩ := finish R d
  have lt : n < R.S n := (lt_next R).mpr le_rfl
  have path (k) (s : k < n) := (q k (s.trans lt)).trans (agree k s)
  rw [a] at mid last
  have atN := (q _ lt).trans mid
  refine ⟨v,f,m,fun k s => (path _ s).trans (e _ s),atN,by rw [r,last];rfl,?_⟩
  rw [level_step,level_same R path,b,atN,R.right_pair,R.left_pair]

theorem frame {x : N} (o : Occurs R p) (eq : R.left p = x) (sz : len R x ≤ x)
    (l : b < len R (word R p)) (h : i < len R (R5WFreeze.row R (replace R p b))) :
    ∃ v, Frame R (replace R p b) i v := by
  obtain ⟨t,rfl⟩ : ∃ t, p = R.pair x t := ⟨_,by rw [← eq,R.pair_unpair]⟩
  simp only [Occurs,R.left_pair,R.right_pair] at o
  rcases o with c|⟨v,h'⟩
  · simp only [word,layer,loc_top R c.1,site,R.left_pair] at l
    simp only [replace,R.left_pair,R.right_pair,if_pos c.1] at h ⊢
    obtain ⟨u,hu,_⟩ := R.append R.zero R.zero (R.pair x R.zero)
    have start : R.left (node R u R.zero) = x := by rw [node,hu,R.left_pair]
    refine frame_of_walk R (u := u) ?_ ?_ ?_ ?_ ?_ h <;>
      simp only [depth,word,base,col,layer,bottom,R.left_pair,R.right_pair,if_pos l,loc_top R l,
        site,level_zero,start,Walk]
    · exact ⟨trivial,fun k e => ((zero_le R k).not_gt e).elim⟩
    · exact fun k e => ((zero_le R k).not_gt e).elim
    exact l
  have eq : t = R.pair x (R.pair (R.left (R.right t))
      (R.pair (R.left (R.right (R.right t))) (R.right (R.right (R.right t))))) := by
    rw [R.pair_unpair,R.pair_unpair,← v,R.pair_unpair]
  generalize R.left (R.right t) = n at eq
  generalize R.left (R.right (R.right t)) = u at eq
  generalize R.right (R.right (R.right t)) = j at eq
  subst t
  simp only [Interior,R.left_pair,R.right_pair] at h'
  have nt (k) : ¬R.pair x (R.pair n (R.pair u k)) < len R x := by
    have p := R.left_le x (R.pair n (R.pair u k))
    rw [R.less] at p
    exact (sz.trans (not_lt.mp p)).not_gt
  simp only [word,layer,loc_inner R sz,site,R.left_pair] at l
  simp only [replace,R.left_pair,R.right_pair,if_neg (nt _)] at h ⊢
  refine frame_of_walk R (u := u) ?_ ?_ ?_ ?_ ?_ h <;>
    simp only [depth,trace,word,base,col,layer,bottom,R.left_pair,R.right_pair,if_neg (nt _),
      loc_inner R sz,site]
  · exact h'.2.1
  · exact fun _ _ => trivial
  exact l

theorem depth_pr : Raw.PR (fun A z => depth A z) := by
  convert choose_pr (Raw.PR.id.right.lt (len_pr Raw.PR.id.left)) Raw.PR.zero Raw.PR.id.right.right.left using 1
  funext M _ _ Y A a
  unfold depth;split <;> simp_all

theorem frame_pr : Raw.PRPred (fun A y => Frame A (A.left (A.left y)) (A.right (A.left y)) (A.right y)) := by
  have z := Raw.PR.id.left.left
  have i := Raw.PR.id.left.right
  have v := Raw.PR.id.right
  have n := depth_pr.comp z
  have s := loc_pr.comp z
  have tr := z.right.right.right.left
  have k := Raw.PR.id.right
  have q := (((v.comp Raw.PR.id.left).pair k).lookup.eq
    (((tr.comp Raw.PR.id.left).pair k).lookup)).allBound n
  have a := (v.pair n).lookup.eq (s.left.left.pair (s.right.pair i))
  have b := (v.pair n.succ).lookup.eq ((get_pr (get_pr s.left.left s.right) i).right.pair Raw.PR.zero)
  have c := (levels_pr.comp (v.pair n.succ)).eq (phys_pr.comp z).succ
  refine ((walk_pr z.left v n.succ).and ((minimal_pr v n.succ).and
    (q.and (a.and (b.and c))))).of_iff ?_
  intro M _ _ Y A y
  simp only [Frame,trace,node,level,word,layer,col,height,R5WFreeze.row,A.left_pair,A.right_pair]

end
end R5WLetterRows
