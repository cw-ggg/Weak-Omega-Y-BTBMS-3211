import R5WCrossSizeWeight
import R5WCrossStepPath

/-! 在模型内部沿每份实际步迹求界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WCrossSize
open R5WInternal R5WBlocks R5WPool R5WBranches R5WCrossStep OneY.PairPTO.ACA Geo Second
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {i j x y z u v n k a b : N} {m : Nat}

abbrev atWord (u i : N) := R.left (node R u i)

theorem linked (p : Physical R m x) (w : Walk R x u n) (l : k < n)
    (h : i ≤ R.left (R.right (node R u k))) :
    mass R (atWord R u (R.S k)) < suffix R (atWord R u k) i := by
  obtain ⟨a,b,e⟩ := w.2 k l
  have q := walk_physical R p w k l.le
  have t := nested R (x := atWord R u k) (fun y s => p.1 y (s.trans q)) a b
  rw [atWord,atWord,e]
  rcases h.eq_or_lt with rfl|lt
  · exact t
  exact t.trans (strict R lt a)

theorem along (p : Physical R m x) (w : Walk R x u n) (l : k < n)
    (h : i ≤ R.left (R.right (node R u k))) :
    mass R (atWord R u n) < suffix R (atWord R u k) i := by
  have fn : Fn R.M (fun j => mass R (atWord R u j)) := by
    have t := (Raw.PR.id.left.pair Raw.PR.id.right).lookup.left
    have f := (number_fn R (sum_pr true t (len_pr t))).comp (pair_fn R (R.M.K u) R.M.idFn)
    simpa only [Function.comp_def,R.left_pair,R.right_pair,id_eq,atWord,node,mass] using f
  suffices t : ∀ j, j ≤ n → k < j → mass R (atWord R u j) < suffix R (atWord R u k) i from t n le_rfl l
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp (((R.M.K k).lt R.M.idFn).imp (fn.lt (R.M.K _))))
  · exact fun _ a => ((zero_le R _).not_gt a).elim
  intro j ih lim t
  have sj := (next R).mp lim
  rcases ((lt_next R).mp t).eq_or_lt with rfl|lt
  · exact linked R p w l h
  exact ((linked R p w sj le_rfl).trans_le (suffix_le R (w.2 j sj).1.le)).trans (ih sj.le lt)

theorem common (w : Walk R x u k) (q : Walk R x v n) (l : k < n)
    (e : ∀ i < k, node R u i = node R v i) : atWord R u k = atWord R v k := by
  rcases R.cases_num k with rfl|⟨j,rfl⟩
  · exact w.1.trans q.1.symm
  have t := (lt_next R).mpr (le_refl j)
  have a := (w.2 j t).2.2
  rw [e _ t] at a
  exact a.trans (q.2 j (t.trans l)).2.2.symm

/-- 对每一个实体子地址成立，发送者可以隔任意内部长度的层。 -/
theorem below (p : Physical R m (R.left z)) (r : Below R z y) : weight R y < weight R z := by
  have last := r.2.1.2.1
  rcases r.2.2.2 with ⟨f,t,_⟩|d
  · exact same R f.2.2.1 t (by rw [f.2.2.1];exact last)
  obtain ⟨u,w,uw,eq,_⟩ := Valid.walk R r.1
  obtain ⟨v,q,vq,eq',_⟩ := Valid.walk R r.2.1
  rw [← r.2.2.1] at q
  have e := common R w q d.1 (fun i l => (uw i l).symm.trans ((d.2.1 i l).trans (vq i (l.trans d.1))))
  have t := d.2.2.1.1
  rw [vq _ d.1] at t
  refine (suffix_le R last.le).trans_lt ?_
  rw [weight,eq',eq,show R.left (node R u (depth R z)) = _ from e]
  exact along R p q d.1 t
end
end R5WCrossSize
