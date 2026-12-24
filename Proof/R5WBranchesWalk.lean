import R5WPoolAddress

/-! Every internal depth is represented by a listed visible stack. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WHistory R5WPool OneY.PairPTO.ACA Geo Second
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x u n y b : N} {f g h : Raw.Func}

def Seen (x b y : N) := ∃ s, Listed R x b s ∧ Attached R s b y s

theorem seen_pr (a : Raw.PR f) (c : Raw.PR g) (d : Raw.PR h) :
    Raw.PRPred (fun A z => Seen A (f A z) (g A z) (h A z)) := by
  have j := Raw.PR.id.right
  have w := Raw.PR.id.left
  have i := index_pr.comp a
  have v := get_pr (i.comp w) j
  refine (((v.left.eq (c.comp w)).and (attached_pr v.right (c.comp w) (d.comp w) v.right)).exBound
    (len_pr i)).of_iff ?_
  intro M _ _ Y A z
  simp only [A.left_pair,A.right_pair]
  constructor
  · rintro ⟨k,l,e,t⟩
    exact ⟨_,⟨k,l,by rw [← e,A.pair_unpair]⟩,t⟩
  rintro ⟨s,⟨k,l,e⟩,t⟩
  exact ⟨k,l,by rw [e,A.left_pair],by rw [e,A.right_pair];exact t⟩

theorem zero_add (z : N) : add R R.zero z = z := by
  refine induction_num R ((add_fn R (R.M.K R.zero) R.M.idFn).eq R.M.idFn)
    ((PA.numbers R.toRaw).add_zero R.zero) ?_ z
  intro i e
  exact ((PA.numbers R.toRaw).add_step _ i).trans (congrArg R.S e)

theorem top (a : Inspect R x) : Seen R x R.zero x := by
  exact ⟨x,a.1,(zero_add R _).symm,fun _ _ => rfl,fun _ _ => by rw [zero_add]⟩

theorem base_le (b i : N) : b ≤ add R b i := by
  have e := (shift_strict R b).monotone (zero_le R i)
  exact ((PA.numbers R.toRaw).add_zero b).symm.le.trans e

theorem descend (a : Inspect R x) (w : Seen R x b y) {i j : N} (l : i < len R y)
    (t : j < len R (get R y i)) :
    Seen R x (R.S (add R b i)) (R.right (get R (get R y i) j)) := by
  obtain ⟨s,m,d,_,g⟩ := w
  have lt : add R b i < len R s := by rw [d];exact shift_strict R b l
  obtain ⟨z,r,h⟩ := a.child m lt (base_le R _ _) (k := j) (by rw [g _ l];exact t)
  rw [g _ l] at h
  exact ⟨z,r,h.1,fun _ _ => rfl,h.2.2⟩

theorem walk_layer (a : Inspect R x) (w : Walk R x u n) :
    ∃ s, Listed R x (level R u n) s ∧ Attached R s (level R u n) (R.left (node R u n)) s := by
  have z := Raw.PR.id.right
  have pr := seen_pr Raw.PR.id.left (levels_pr.comp z) z.lookup.left
  have ad : Ad R.M (fun k => Seen R x (level R u k) (R.left (node R u k))) := by
    obtain ⟨c,_,p⟩ := pr
    have f : Fn R.M (fun k => R.pair x (R.pair u k)) := by
      rw [R.p]; exact (R.M.K _).pair ((R.M.K _).pair R.M.idFn)
    refine (R.run_def c f (R.M.K R.one)).of_eq ?_
    intro k
    rw [p]
    simp only [level,node,R.left_pair,R.right_pair]
  suffices ∀ k, k ≤ n → Seen R x (level R u k) (R.left (node R u k)) from this n le_rfl
  apply induction_num R ((R.M.idFn.le (R.M.K n)).imp ad)
  · intro _;rw [level_zero,w.1];exact top R a
  intro k ih l
  have t := (R5WBlocks.next R).mp l
  obtain ⟨f,g,e⟩ := w.2 k t
  rw [level_step,e]
  exact descend R a (ih t.le) f g
end
end R5WBranches
