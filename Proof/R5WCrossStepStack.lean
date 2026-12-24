import R5WCrossStepCheck

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WCrossStep
open OneY.PairPTO.ACA Geo R5WInternal R5WBranches R5WPool R5WBlocks R5WFreeze
open R5WTerminal (Span)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z y w i j k n u v : N}
open R5WHistory (Listed Attached Inspect index_pr attached_pr)
variable {s : N} {f g h : Raw.Func}

def Follows (s u n : N) := ∀ i < n, ∀ j < R.S (R.left (R.right (node R u i))),
  add R (level R u i) j < level R u n ∧ get R s (add R (level R u i) j) = get R (R.left (node R u i)) j

theorem follows_pr (a : Raw.PR f) (b : Raw.PR g) (c : Raw.PR h) :
    Raw.PRPred (fun A z => Follows A (f A z) (g A z) (h A z)) := by
  have t := Raw.PR.id.left
  have i := Raw.PR.id.right
  have p := (b.comp t).pair i
  have k := add_pr ((levels_pr.comp p).comp t) i
  have l := k.lt ((levels_pr.comp (b.pair c)).comp t.left)
  have q := (get_pr (a.comp t.left) k).eq (get_pr (p.lookup.left.comp t) i)
  refine (((l.and q).allBound p.lookup.right.left.succ).allBound c).of_iff ?_
  intro M _ _ V B z
  simp only [B.left_pair,B.right_pair];rfl

def Actual (x u n : N) := ∃ s, Listed R x (level R u n) s ∧
  Attached R s (level R u n) (R.left (node R u n)) s ∧ Follows R s u n

theorem actual_pr (a : Raw.PR f) (b : Raw.PR g) (c : Raw.PR h) :
    Raw.PRPred (fun A z => Actual A (f A z) (g A z) (h A z)) := by
  have j := Raw.PR.id.right
  have w := Raw.PR.id.left
  have i := index_pr.comp a
  have v := get_pr (i.comp w) j
  have d := (levels_pr.comp (b.pair c)).comp w
  have y := (b.pair c).lookup.left.comp w
  refine (((v.left.eq d).and ((attached_pr v.right d y v.right).and
    (follows_pr v.right (b.comp w) (c.comp w)))).exBound (len_pr i)).of_iff ?_
  intro M _ _ Y A z
  simp only [A.left_pair,A.right_pair]
  constructor
  · rintro ⟨k,l,e,t⟩; exact ⟨_,⟨k,l,by rw [level,← e,A.pair_unpair]⟩,t⟩
  rintro ⟨s,⟨k,l,e⟩,t⟩
  exact ⟨k,l,by rw [e,A.left_pair,level],by rw [e,A.right_pair];exact t⟩

theorem stack (a : Inspect R x) (w : Walk R x u n) : Actual R x u n := by
  have pr := actual_pr Raw.PR.id.left Raw.PR.id.right.left Raw.PR.id.right.right
  have ad : Ad R.M (Actual R x u) := by
    obtain ⟨c,_,p⟩ := pr
    have f : Fn R.M (fun k => R.pair x (R.pair u k)) := by
      rw [R.p]; exact (R.M.K _).pair ((R.M.K _).pair R.M.idFn)
    refine (R.run_def c f (R.M.K R.one)).of_eq ?_
    intro k;rw [p];simp only [R.left_pair,R.right_pair]
  suffices ∀ k, k ≤ n → Actual R x u k from this n le_rfl
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp ad)
  · intro _
    obtain ⟨s,r,h⟩ := top R a
    refine ⟨s,by rw [level_zero];exact r,by rw [level_zero,w.1];exact h,?_⟩
    exact fun i l => ((zero_le R i).not_gt l).elim
  intro k ih l
  have t := (R5WBlocks.next R).mp l
  obtain ⟨f,g,e⟩ := w.2 k t
  obtain ⟨s,ls,att,follow⟩ := ih t.le
  let b := level R u k
  let c := R.left (R.right (node R u k))
  have bound : add R b c < len R s := by rw [att.1];exact shift_strict R _ f
  obtain ⟨z,r,p⟩ := a.child ls bound (base_le R _ _) (k := R.right (R.right (node R u k)))
    (by rw [att.2.2 _ f];exact g)
  rw [att.2.2 _ f,← e,← level_step] at p
  refine ⟨z,by rw [level_step];exact r,⟨p.1,fun _ _ => rfl,p.2.2⟩,?_⟩
  intro i li j h
  rcases ((lt_next R).mp li).eq_or_lt with rfl|lt
  · have low := (lt_next R).mp h
    have bnd : add R (level R u i) j < level R u (R.S i) := by
      rw [level_step,lt_next];exact (shift_strict R _).monotone low
    exact ⟨bnd,(p.2.1 _ bnd).trans (att.2.2 _ (low.trans_lt f))⟩
  obtain ⟨v,d⟩ := follow i lt j h
  have bnd : add R (level R u i) j < level R u (R.S k) := by
    rw [level_step,lt_next];exact v.le.trans (base_le R _ _)
  exact ⟨bnd,(p.2.1 _ bnd).trans d⟩

theorem visible (a : Inspect R (R.left z)) (v : Valid R z) :
    ∃ s, Listed R (R.left z) (R5WBranches.base R z) s ∧
      Attached R s (R5WBranches.base R z) (word R z) s ∧
      ∀ w, w = z ∨ Below R w z → get R s (phys R w) = row R w := by
  obtain ⟨u,p,agree,wordEq,baseEq⟩ := Valid.walk R v
  obtain ⟨s,ls,att,follow⟩ := stack R a p
  rw [← wordEq,← baseEq] at att
  refine ⟨s,by rw [baseEq];exact ls,att,?_⟩
  rintro w (rfl|down)
  · exact att.2.2 _ v.2.1
  rcases down.2.2.2 with ⟨f,_⟩|d
  · change get R s (add R (R5WBranches.base R w) (col R w)) = get R (word R w) (col R w)
    rw [f.2.2.1,f.2.2.2];exact att.2.2 _ (f.2.2.1 ▸ down.1.2.1)
  obtain ⟨b,q,pre,line,lev⟩ := Valid.walk R down.1
  have common (i) (l : i < depth R w) : node R b i = node R u i :=
    (pre _ l).symm.trans ((d.2.1 _ l).trans (agree _ (l.trans d.1)))
  have here : word R w = R.left (node R u (depth R w)) := by
    rw [line]
    rcases R.cases_num (depth R w) with h|⟨j,h⟩
    · rw [h,q.1,p.1,down.2.2.1]
    have lt : j < depth R w := by rw [h,lt_next]
    have e := (q.2 j lt).2.2
    rw [h,e,common _ lt];exact (p.2 _ (lt.trans d.1)).2.2.symm
  have l := d.2.2.1.1
  rw [agree _ d.1] at l
  unfold row phys R5WPool.number
  change get R s (add R (R5WBranches.base R w) (col R w)) = _
  rw [lev,level_eq R common,here]
  exact (follow _ d.1 _ ((lt_next R).mpr l)).2
end
end R5WCrossStep
