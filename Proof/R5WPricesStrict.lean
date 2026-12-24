import R5WPricesScan

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WPrices
open R5WInternal R5WCode R5WBlocks R5WChanges OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N A : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} {R : RawModel W}
  {n : Nat} {D : Decoder n} {c i j k l : N} [LinearOrder A] {f : N → A}

theorem Reads.dom (r : Reads R D c f k) (a : i < k) (b : j < k) (h : f i < f j) :
    ∃ t, j ≤ t ∧ t < k ∧ keep R D c k t ∧ f i < f t := by
  let P := fun x => ∃ t, x ≤ t ∧ t < k ∧ W (indexOf D.compare.program) (val R c i) (val R c t)
  have t : Ad R.M P := by
    have v : Fn R.M (val R c) := by
      unfold val R5WInternal.get
      rw [R.p]
      exact (number_fn R (show Raw.PR readCell from compute_pr _ _).right).comp ((R.M.K c).pair R.M.idFn)
    exact R.M.ex (p := fun x t => x ≤ t ∧ t < k ∧ W (indexOf D.compare.program) (val R c i) (val R c t))
      (fun x y => (x.le y).and ((y.lt (R.M.K k)).and (R.relation _ (R.M.K _) (v.comp y))))
  obtain ⟨u,z,m⟩ := R.M.least t.neg ⟨k,by rintro ⟨_,e,d,_⟩;exact d.not_ge e⟩
  have ju : j < u := lt_of_not_ge fun d => z ⟨j,d,b,(r _ a _ b).mpr h⟩
  rcases R.cases_num u with e|⟨w,rfl⟩
  · exact ((zero_le R j).not_gt (ju.trans_eq e)).elim
  obtain ⟨x,xw,xk,g⟩ := not_not.mp (show ¬¬P w from fun l => ((lt_next R).mpr le_rfl).not_ge (m _ l))
  have lt := (r _ a _ xk).mp g
  refine ⟨x,((lt_next R).mp ju).trans xw,xk,(r.iff_keep xk).mpr ?_,lt⟩
  intro y yk xy
  exact le_of_not_gt fun l => z ⟨y,(next R).mpr (xw.trans_lt xy),yk,(r _ a _ yk).mpr (lt.trans l)⟩

theorem Reads.rise (r : Reads R D c f k) (a : i < k) :
    Diff (word R D c f i) (word R D c f k) := by
  have big : count R D c k i < count R D c k k := by
    rcases R.cases_num k with e|⟨w,rfl⟩
    · exact ((zero_le R i).not_gt (a.trans_eq e)).elim
    have s : keep R D c (R.S w) w := fun _ l t _ => t.not_ge ((lt_next R).mp l)
    exact ((maxima D).mono R _ ((lt_next R).mp a)).trans_lt (inc R D s ((lt_next R).mpr le_rfl))
  obtain ⟨x,b,p,e⟩ := pos R D big
  refine ⟨_,fun _ d => (r.pre a.le d).symm,?_⟩
  rw [← e,at_keep R D f b p,e]
  by_cases l : count R D c k i < count R D c i i
  case neg => rw [word,dif_neg l]; exact WithBot.bot_lt_coe _
  obtain ⟨y,d,q,g⟩ := pos R D l
  rw [← g,at_keep R D f d q,WithBot.coe_lt_coe]
  by_contra! bad
  have t : keep R D c k y := by
    refine (r.iff_keep (d.trans a)).mpr ?_
    intro z zk yz
    by_cases zi : z < i
    · exact ((r.short a.le).iff_keep d).mp q _ zi yz
    by_contra! v
    obtain ⟨w,o,wk,s,h⟩ := r.dom (d.trans a) zk v
    have xw : x ≤ w := le_of_not_gt fun u => (inc R D s u).not_ge
      (e.trans_le ((maxima D).mono R _ ((le_of_not_gt zi).trans o)))
    have wx : f w ≤ f x := xw.eq_or_lt.elim (fun t => t ▸ le_rfl) ((r.iff_keep b).mp p _ wk)
    exact h.not_ge (wx.trans bad)
  have eq : count R D c i y = count R D c k y := by
    refine agree R D (fun z h => ⟨?_,fun u m v => u m (v.trans a)⟩) y le_rfl
    intro u m v w
    by_cases l : m < i
    · exact u m l w
    exact mt (r _ ((h.trans d).trans a) _ v).mp (not_lt.mpr
      (((r.iff_keep (d.trans a)).mp t _ v (d.trans_le (le_of_not_gt l))).trans
        (((r.short a.le).iff_keep (h.trans d)).mp u _ d h)))
  exact (inc R D t d).ne (eq.symm.trans g)
end
end R5WPrices
