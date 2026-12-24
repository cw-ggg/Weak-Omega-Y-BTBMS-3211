import R5WPoolLocal

/-! Read the layer and absolute frame along the actual coded walk. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Geo Classical R5KProgram
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {x y u n i : N}

def climb : Raw.Func := fun A z => A.S (add A (A.right (A.right z))
  (A.left (A.right (node A (A.left z) (A.left (A.right z))))))

theorem climb_pr : Raw.PR climb :=
  (add_pr Raw.PR.id.right.right (Raw.PR.id.left.pair Raw.PR.id.right.left).lookup.right.left).succ

def levels : Raw.Func := fun A z =>
  (A.total (.prec .zero climb_pr.choose) ⟨trivial,climb_pr.choose_spec.1⟩ z).choose

theorem levels_pr : Raw.PR levels := ⟨.prec .zero climb_pr.choose,⟨trivial,climb_pr.choose_spec.1⟩,
  fun A z => (A.total (.prec .zero climb_pr.choose) ⟨trivial,climb_pr.choose_spec.1⟩ z).choose_spec⟩

def level (u n : N) := levels R (R.pair u n)

theorem level_run (u n : N) : R.run (.prec .zero climb_pr.choose) (R.pair u n) (level R u n) :=
  (R.total (.prec .zero climb_pr.choose) ⟨trivial,climb_pr.choose_spec.1⟩ _).choose_spec

theorem level_zero (u : N) : level R u R.zero = R.zero :=
  (R.zero_eq _ _).mp ((R.prec_zero _ _ _ _).mp (level_run R u _))

theorem level_step (u n : N) : level R u (R.S n) =
    R.S (add R (level R u n) (R.left (R.right (node R u n)))) := by
  symm
  apply (R.run_iff (level_run R u _)).mp
  apply (R.prec_succ _ _ _ _ _).mpr
  refine ⟨_,level_run R u n,?_⟩
  simpa only [climb,R.left_pair,R.right_pair] using
    climb_pr.choose_spec.2 R (R.pair u (R.pair n (level R u n)))

theorem choose_pr {P : Raw.Pred} {f g : Raw.Func} (p : Raw.PRPred P) (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PR (fun A x => if P A x then f A x else g A x) := by
  obtain ⟨c,h,w⟩ := p
  obtain ⟨d,k,r⟩ := b.pair a
  refine ⟨.comp (.prec .left (.comp .right .left)) (.pair d (Raw.bit c)),
    ⟨⟨trivial,trivial,trivial⟩,k,Raw.bit_noSearch h⟩,?_⟩
  intro M _ _ Y B z
  have eq := (B.bit_iff c h z).trans (w B z)
  dsimp only
  split
  · next e =>
    rw [B.comp_eval (B.pair_eval (r B z) (eq.mpr e)),RawModel.one,B.prec_succ]
    refine ⟨_,(B.prec_zero _ _ _ _).mpr (B.left_eval _ _),?_⟩
    rw [B.comp_eval (B.left_eval _ _)]
    exact B.right_eval _ _
  · next e =>
    have no := (B.bit_output c h z).resolve_right (mt eq.mp e)
    rw [B.comp_eval (B.pair_eval (r B z) no),B.prec_zero]
    exact B.left_eval _ _

def loc (z : N) :=
  let y := R.left z
  let i := R.right z
  let w := R.right i
  let n := R.left w
  let u := R.left (R.right w)
  if i < len R y then site R y R.zero i else
    site R (R.left (node R u n)) (level R u n) (R.right (R.right w))

theorem loc_pr : Raw.PR (fun A z => loc A z) := by
  have i := Raw.PR.id.right
  have y := Raw.PR.id.left
  have w := i.right
  have p := w.right.left.pair w.left
  convert choose_pr (i.lt (len_pr y)) (site_pr y Raw.PR.zero i)
    (site_pr p.lookup.left (levels_pr.comp p) w.right.right) using 1
  funext M _ _ Y B z
  unfold loc
  dsimp only
  split <;> simp_all only [level,node]

theorem loc_top (h : i < len R y) : loc R (R.pair y i) = site R y R.zero i := by
  simp only [loc,R.left_pair,R.right_pair,if_pos h]

theorem loc_inner (h : len R x ≤ x) (n u i : N) :
    loc R (R.pair x (R.pair x (R.pair n (R.pair u i)))) =
      site R (R.left (node R u n)) (level R u n) i := by
  have l := R.left_le x (R.pair n (R.pair u i))
  rw [R.less] at l
  simp only [loc,R.left_pair,R.right_pair,if_neg (h.trans (not_lt.mp l)).not_gt]

theorem level_bound (p : Physical R m x) (w : Walk R x u n) :
    level R u n ≤ x ∧ R.left (node R u n) ≤ x := by
  obtain ⟨_,q,bin,init,law⟩ := p
  have f : Fn R.M (level R u) := by
    unfold level
    rw [R.p]
    exact (number_fn R levels_pr).comp ((R.M.K u).pair R.M.idFn)
  have g : Fn R.M (fun k => R.left (node R u k)) := by
    unfold node
    simp only [R.get,R.fl]
    exact (show Fn R.M R.M.left from R.M.left_fn).comp ((R.M.K _).idx R.M.idFn)
  have path : ∀ k, k ≤ n → q (level R u k) (R.left (node R u k)) := by
    apply induction_num R ((R.M.idFn.le (R.M.K n)).imp (bin f g))
    · intro _; rw [level_zero,w.1];exact init
    intro i ih l
    have t := (R5WBlocks.next R).mp l
    obtain ⟨a,b,e⟩ := w.2 i t
    rw [level_step,e]
    exact ((law _ _ (ih t.le)).2.2.2 _ a _ b).1.2.2.2.2.2
  have b := law _ _ (path n le_rfl)
  exact ⟨b.1,b.2.1⟩

def Valid (x z : N) := ∃ y ≤ x, ∃ b ≤ x, ∃ i < len R y, z = site R y b i

theorem located (p : Physical R m x) (a : R.left y = x) (occ : Occurs R y) :
    Valid R x (loc R y) := by
  obtain ⟨t,rfl⟩ : ∃ t, y = R.pair x t := ⟨_,by rw [← a,R.pair_unpair]⟩
  simp only [Occurs,R.left_pair,R.right_pair] at occ
  rcases occ with h|⟨e,h⟩
  · exact ⟨x,le_rfl,R.zero,zero_le R _,_,h.1,loc_top R h.1⟩
  have b := level_bound R p h.2.1
  refine ⟨_,b.2,_,b.1,_,h.2.2.2.2.1,?_⟩
  have eq : t = R.pair x (R.pair (R.left (R.right t))
      (R.pair (R.left (R.right (R.right t))) (R.right (R.right (R.right t))))) := by
    rw [R.pair_unpair,R.pair_unpair,← e,R.pair_unpair]
  exact (congrArg (fun s => loc R (R.pair x s)) eq).trans
    (loc_inner R (p.1 x le_rfl).1 _ _ _)
end
end R5WPool
