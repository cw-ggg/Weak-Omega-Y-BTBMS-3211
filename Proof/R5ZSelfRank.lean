import R5ZSelfRankRoute
/-! 同一个零号旧窗口中，原词的绝对秩由一条七位标准词的局部权标定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfRank
open OmegaY.Normalization
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.PTO (rho)
open R5Z.Letter (Strong Relative Epsilon)
open R5TriProbe (R)
open R5ZChain.RankBridge (inner_suffix limit_strong window limit_of_last)
open R5ZSelfReadY (original)
open R5ZSelfPassBT (B₀)
open R5WReselectReview (Cut)
open scoped Ordinal
noncomputable section

def marker := [1,4,2,5,15,24,51]

def Local (x : Cut) (s : GeneratedExpr) := R5Global.Layers.Beyond.Inner 0 (R5Series.Figure.raw s x)

theorem strong : ∃ t : Expr, t.val = [1,2,5,15,24,51] ∧ Strong t ∧ Relative t ∧ rank t = rho src := by
  have e : Epsilon src.val := R5ZSelfWriteY.original.choose_spec.2.1
  obtain ⟨a,b,_⟩ := R5Z.StrongRun.output_spec e
  refine ⟨_,?_,a,b,(R5Z.StrongRun.output_rank e).trans (generated_rank src)⟩
  change R5Z.StrongRun.strong src.val.val = _
  rw [left];exact R5ZSelfWriteY.encoded.1

theorem limits : R5Global.Layers.Eps.Limit (rho src) ∧ R5Global.Layers.Eps.Limit (R dst) := by
  obtain ⟨t,e,q,g,z⟩ := strong
  refine ⟨limit_strong q g z.symm (by rw [e];decide),limit_of_last ?_ ?_⟩
  · rw [right,R5Global.Layers.Eps.LastB,R5Global.Level.RawClean,R5ZSelfPassBT.spelled];decide +kernel
  have f := R5Z.Cantor.Queries.LiftRun.Self.target.fixed
  rw [R5Z.Cantor.Queries.Fixed,←right,R5Z.Cantor.b_score] at f
  exact R5Z.Letter.above_one f

theorem marker_iff {x : Cut} {s : GeneratedExpr} (h : Local x s) (f : ω ^ R x = R x) :
    (rho src < R x ↔ marker < s.val.val) ∧
    (rho src = R x ↔ marker = s.val.val) ∧
    (R x < rho src ↔ s.val.val < marker) := by
  obtain ⟨t,a,u,v,e⟩ := strong
  obtain ⟨y,b,g,p,q⟩ := inner_suffix h f
  have j : s.val.val.take 2 = [1,4] := (R5Series.Figure.Gate.Zero.lower h.1).2.2.1
  have k : [1,4] ++ s.val.val.drop 2 = s.val.val := by rw [←j,List.take_append_drop]
  have w : rank t = rank y ↔ t.val = y.val := by
    refine ⟨fun i => congrArg Subtype.val (R5Z.Letter.unique u.toThin v g.toThin p i),?_⟩
    exact fun i => congrArg rank (Subtype.ext i)
  rw [←e,←q,R5Z.Letter.rank_iff u.toThin v g.toThin p,w,R5Z.Letter.rank_iff g.toThin p u.toThin v]
  change (t.val < y.val ↔ _) ∧ _ ∧ (y.val < t.val ↔ _)
  rw [a,b,←k]
  simp [marker]

theorem shortBound : R dst < R5Global.Level.root 0 := by
  change R dst < OmegaY.PTO.b 2
  rw [R5ZStableSeeds.rank 1]
  exact bracketB.2.trans ((R5TriProbe.compare _ _).mpr (R5TriProbe.children 1 1).2)

theorem ordinaryWindow : ∃! s, Local dst s := window (zero_lt_one.trans limits.2.1) shortBound

theorem readBack {s : GeneratedExpr} (h : Local dst s) :
    (rho src < R dst ↔ marker < s.val.val) ∧
    (R5Translator.EqualRank original B₀ ↔ marker = s.val.val) ∧
    (R dst < rho src ↔ s.val.val < marker) := by
  rw [equal];exact marker_iff h limits.2.2.1

theorem calibration : ∃ s : GeneratedExpr, s.val.val = marker ∧
    R5Series.wt 2 (R5Series.board s) = rho src ∧ rho s = OmegaY.PTO.b 2 * rho src := by
  let x := R5WEquality.iso src
  have e : R x = rho src := R5HighIntegrate.rank _ _
  have b : R x < R5Global.Level.root 0 := by
    rw [e]
    exact bracketY.2.trans (OmegaY.PTO.child_lt (OmegaY.PTO.root 2) (by decide) 3)
  obtain ⟨s,u,_⟩ := window (show 0 < R x by rw [e];exact zero_lt_one.trans limits.1.1) b
  have f : ω ^ R x = R x := by rw [e];exact limits.1.2.1
  obtain ⟨k,w,_⟩ := R5Series.Figure.Gate.Zero.slice u.1
  refine ⟨s,((marker_iff u f).2.1.mp e.symm).symm,w.trans e,?_⟩
  rw [←R5Series.core,k.rank,w,f,e]

theorem extra : ∃ t y, R5ZChain.RankBridge.MatchStep src (R5WEquality.iso src) t y := by
  have h : rho src = R (R5WEquality.iso src) := (R5HighIntegrate.rank _ _).symm
  exact R5ZChain.RankBridge.extend (by rw [left];decide) h (h ▸ limits.1)
end
end R5ZSelfRank
