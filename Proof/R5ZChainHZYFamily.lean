import R5ZChainHZYMatch

/-! 在旧等秩族的共同上确界以上继续严格迭代，均在 D 和 Z 以下。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Roof
open R5ZChain.RankBridge R5Series.Figure
open R5Global.Layers hiding pair
open R5PointAnchor (child code)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
noncomputable section

def step (k : ℕ) := ELimit.chain (raw Y X) k

theorem succ (k : ℕ) : step (k+1) = ELimit.peak (step k) := rfl

theorem words (k : ℕ) : (step k).1 = crest ++ (List.replicate k [4,5]).flatten := by
  induction k with
  | zero => exact word
  | succ k ih =>
    change (step k).1 ++ [4,5] = _
    rw [ih,List.replicate_succ',List.flatten_append,List.append_assoc];rfl

theorem forest (k : ℕ) : (code A).columns <+: cols (step k) := by
  induction k with
  | zero =>
    change _ <+: (code X).columns;rw [seed,rootCols,List.append_assoc];exact List.prefix_append _ _
  | succ k ih => rw [succ,ELimit.cols];exact ih.trans (List.prefix_append _ _)

theorem earlier {x : Cut} (e : (code A).columns <+: (code x).columns) : R x < R D := by
  rw [R5TriProbe.compare]
  apply (All.prior_iff ([],x.val.val) ([],D.val.val)).mp
  change All.prior (code x).columns (code D).columns
  obtain ⟨cs,h⟩ := e
  rw [← h,code,A,baseX,Path.raw,R5ZCheck.Chain.encoded,code,double_eq]
  simp only [doubleRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil]
  rfl

theorem members (k : ℕ) : ∃ v x, step k = raw v x ∧ rho v = R x ∧ Eps.Limit (R x) ∧
    R x = ELimit.level (R X) k := by
  induction k with
  | zero => exact ⟨_,_,rfl,equal,double.1,rfl⟩
  | succ k ih =>
    obtain ⟨v,x,e,f,z,u⟩ := ih
    have m : 2 ∈ (step k).1 := by rw [words];exact List.mem_append_left _ (by decide)
    rw [e] at m
    obtain ⟨t,y,s⟩ := extend (v:=v) m f z
    refine ⟨_,_,?_,s.equal,s.fixed,?_⟩
    · rw [succ,e];exact Prod.ext s.weak.symm s.forest.symm
    rw [s.value,u];rfl

theorem bounds {k : ℕ} {v : GeneratedExpr} {x : Cut} (e : step k = raw v x) (f : rho v = R x) :
    R x < R D ∧ R x < rho upper ∧ Common v := by
  have u : v.val.val = crest ++ (List.replicate k [4,5]).flatten := (congrArg Prod.fst e).symm.trans (words k)
  have l : rho v < rho upper := by
    rw [compare,u,upper_word];exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 8 < 9))))))
  have p := forest k;rw [e] at p
  exact ⟨earlier p,f.symm.trans_lt l,shared (by rw [u];apply le_of_lt;exact .cons (.cons (.rel (by decide : 4 < 9))))⟩

theorem family (k : ℕ) : ∃ v x t y, step k = raw v x ∧ step (k+1) = raw t y ∧
    MatchStep v x t y ∧ rho v = R x ∧ R X ≤ R x ∧ R y < R D ∧ R y < rho upper ∧ Common v ∧ Common t ∧
    ∀ i, R x < R (child y i) ∧ R (child y i) < R y := by
  obtain ⟨v,x,e,f,z,h⟩ := members k
  have m : 2 ∈ (step k).1 := by rw [words];exact List.mem_append_left _ (by decide)
  rw [e] at m
  obtain ⟨t,y,s⟩ := extend (v:=v) m f z
  have b : step (k+1) = raw t y := by rw [succ,e];exact Prod.ext s.weak.symm s.forest.symm
  obtain ⟨o,l,g⟩ := bounds b s.equal
  refine ⟨_,_,_,_,e,b,s,f,?_,o,l,(bounds e f).2.2,g,?_⟩
  · rw [h];clear e f z h b s m o l g
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (Eps.gt _).le
  intro i;rw [(s.ranks i).2,s.value]
  exact stage_between (Eps.limit _) (Eps.gt _) i
end
end R5ZChain.HZY.Roof
