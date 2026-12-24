import R5WCrossStepPath

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WCrossStep
open OneY.PairPTO.ACA Geo R5WInternal R5WBranches R5WPool R5WBlocks R5WFreeze
open R5WTerminal (Span)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z y w i j k n u v : N}
variable {f g : Raw.Func}

theorem depth_pr : Raw.PR (fun A z => depth A z) := by
  have a := Raw.PR.id.right
  convert choose_pr (a.lt (len_pr Raw.PR.id.left)) Raw.PR.zero a.right.left using 1
  funext M _ _ V B z; unfold depth; split <;> simp_all

theorem trail_pr : Raw.PR (fun A z => trail A z) := by
  have a := Raw.PR.id.right
  convert choose_pr (a.lt (len_pr Raw.PR.id.left)) Raw.PR.zero a.right.right.left using 1
  funext M _ _ V B z; unfold trail; split <;> simp_all

theorem valid_pr : Raw.PRPred (fun A z => Valid A z) := by
  have x := Raw.PR.id.left
  have r := Raw.PR.id.right
  have d := depth_pr
  have t := trail_pr
  have l := loc_pr
  refine ((x.lt (len_pr x)).neg.and ((l.right.lt (len_pr l.left.left)).and
    ((r.lt (len_pr x)).or ((r.left.eq x).and ((Raw.PR.zero.lt d).and
     ((walk_pr x t d).and (((t.pair d).lookup.right.eq Raw.PR.zero).and (minimal_pr t d)))))))).of_iff ?_
  intro M _ _ V B i; simp only [Valid,not_lt];rfl

theorem span_pr (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PRPred (fun A z => Span A (f A z) (g A z)) := by
  have i := Raw.PR.id.right
  have t := a.comp Raw.PR.id.left
  have l := loc_pr.comp t
  have c := get_pr l.left.left i
  refine (((l.right.lt i).imp ((Raw.PR.zero.lt (len_pr c)).and
    ((phys_pr.comp t).lt (get_pr c Raw.PR.zero).left))).allBound b.succ).of_iff ?_
  intro M _ _ V B z; simp only [B.left_pair,B.right_pair];rfl

theorem below_pr : Raw.PRPred (fun A z => Below A (A.left z) (A.right z)) := by
  have a := Raw.PR.id.left
  have b := Raw.PR.id.right
  have l := loc_pr.comp a
  have r := loc_pr.comp b
  have s := depth_pr.comp a
  have t := depth_pr.comp b
  have u := trail_pr.comp a
  have v := trail_pr.comp b
  have f := (s.eq t).and ((u.eq v).and ((l.left.left.eq r.left.left).and (l.left.right.eq r.left.right)))
  have same := f.and ((l.right.lt r.right).and (span_pr a r.right))
  have old := ((((u.comp a).pair b).lookup.eq ((v.comp a).pair b).lookup).allBound s)
  have j := (v.pair s).lookup.right.left
  have gate := (j.lt l.right).neg.and ((j.lt (len_pr l.left.left)).and (span_pr a j))
  have deep := (s.lt t).and (old.and (gate.and ((phys_pr.comp a).lt r.left.right)))
  refine ((valid_pr.pre a).and ((valid_pr.pre b).and ((a.left.eq b.left).and (same.or deep)))).of_iff ?_
  intro M _ _ V B z
  simp only [B.left_pair,B.right_pair,not_lt];rfl

theorem step_pr : Raw.PRPred (fun A z => Step A (A.left z) (A.right z)) :=
  below_pr.and (reply_pr Raw.PR.id.right (phys_pr.comp Raw.PR.id.left))

theorem Valid.move (h : Valid R z) (b : j < len R (word R z)) :
    Valid R (replace R z j) ∧ R.left z = R.left (replace R z j) ∧ Flat R z (replace R z j) ∧
      col R (replace R z j) = j := by
  by_cases l : R.right z < len R (R.left z)
  · have p : j < len R (R.left z) := by
      simpa only [word,layer,loc,if_pos l,site,R.left_pair] using b
    simp only [replace,if_pos l,Valid,Flat,trail,depth,col,word,layer,loc,R5WBranches.base,
      R5WPool.bottom,site,R.left_pair,R.right_pair,if_pos p]
    exact ⟨⟨h.1,p,.inl p⟩,trivial,⟨trivial,trivial,trivial,trivial⟩,trivial⟩
  obtain ⟨_,p,w,t,m⟩ := h.2.2.resolve_left l
  have a : j < len R (R.left (node R (trail R z) (depth R z))) := by
    simpa only [trail,depth,word,layer,loc,if_neg l,site,R.left_pair] using b
  have eq : replace R z j = inner R (R.left z) (depth R z) (trail R z) j := by
    simp only [replace,inner,depth,trail,if_neg l]
  rw [eq]
  refine ⟨valid_inner R h.1 p w t m a,?_,?_⟩
  · rw [inner,R.left_pair]
  simp only [Flat,inner,trail,depth,col,word,layer,loc,R5WBranches.base,R5WPool.bottom,site,
    R.left_pair,R.right_pair,if_neg l,if_neg (not_top R h.1 _)]
  exact ⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩

theorem lift_step (v : Valid R z) (seen : Seen R x (R5WBranches.base R z) (word R z))
    (a : R5WHistory.Inspect R x) (s : R5WHistory.Readable R x) (st : R5WFreeze.Step R z y) :
    Step R z y := by
  obtain ⟨w,t,f,_⟩ := Valid.move R v st.2.1
  rw [st.2.2.2.1] at w t f
  exact ⟨⟨v,w,t,.inl ⟨f,st.1,R5WTerminal.span_step R seen a s st⟩⟩,st.2.2.2.2⟩
end
end R5WCrossStep
