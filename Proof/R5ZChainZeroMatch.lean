import R5ZChainZeroColumns

/-! 从任意已配对的 ε 极限出发，底父共用的列群在实际可达时等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open R5Global.Layers Ordinal
open scoped Ordinal
noncomputable section
local notation "B" => R5Series.board
local notation "F" => R5PointAnchor.code
local notation "ch" => OmegaY.PTO.child
variable {a h : ℕ} {v t : GeneratedExpr} {x y : Cut}

structure Pair (v : GeneratedExpr) (x : Cut) : Prop where
  has : 2 ∈ v.val.val
  wide : 0 < (F x).columns.length
  equal : rho v = R x
  fixed : Eps.Limit (R x)

theorem pairSup {i j : ℕ} (p : (B t).Peak j G i) (w : (B t).n = j+1) (l : R5PointAnchor.Live (F y))
    (m : 2 ∈ t.val.val) (b : 0 < (F y).columns.length) (q : ∀ n, Pair (ch t n) (child y n)) : Pair t y := by
  have e := R5PointAnchor.rank_limit l
  refine ⟨m,b,?_,(q 0).fixed.1.trans (R5PointAnchor.smaller l.ne _),?_,?_⟩
  · rw [← core,wt_limit p w (Nat.zero_le _),e]
    apply congrArg iSup;funext n;rw [← R5Series.native _ w,core,(q n).equal]
  · rw [e,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    exact congrArg iSup (funext fun n => (q n).fixed.2.1)
  intro o k
  rw [e,Ordinal.lt_iSup_iff] at k
  obtain ⟨n,d⟩ := k
  exact ((q n).fixed.2.2 _ d).trans (R5PointAnchor.smaller l.ne _)

structure Block (v : GeneratedExpr) (x : Cut) (t : GeneratedExpr) (y : Cut) (h : ℕ) : Prop where
  pre : t.val.val.take v.val.val.length = v.val.val
  flat : Flat t v.val.val.length h
  cols : (F y).columns = tail (F x).columns h

theorem Block.word (r : Block v x t y h) : t.val.val = v.val.val ++ 4 :: List.replicate h 5 := by
  conv => lhs;rw [r.flat.word,r.pre]

theorem Block.first (r : Block v x t y (h+1)) (q : Pair v x) : Block v x (ch t 0) (child y 0) h := by
  have f := r.flat.copy 0;rw [Nat.zero_mul,Nat.add_zero] at f
  exact ⟨r.flat.start.trans r.pre,f,(repeatB r.cols q.wide).1⟩

theorem Block.next (r : Block v x t y (h+1)) (q : Pair v x) (n : ℕ) :
    Block (ch t n) (child y n) (ch t (n+1)) (child y (n+1)) h := by
  have l : (ch t n).val.val.length = v.val.val.length+(n+1)*(h+1) := by
    rw [(r.flat.copy n).length,Nat.succ_mul];omega
  refine ⟨?_,?_,(ordinary r.cols q.wide n).1⟩
  · rw [l];exact r.flat.next n
  rw [l];exact r.flat.copy _

theorem block (q : Pair v x) (r : Block v x t y (h+1)) : Pair t y := by
  induction h generalizing v x t y with
  | zero =>
    have m : 2 ∈ t.val.val := by rw [r.word];exact List.mem_append_left _ q.has
    have l : 0 < (F y).columns.length := by rw [r.cols,size];omega
    obtain ⟨s,z,b⟩ := RankBridge.extend q.has q.equal q.fixed
    obtain rfl : t = s := Subtype.ext (Subtype.ext (r.word.trans b.weak.symm))
    have e : (F z).columns = tail (F x).columns 1 := by
      rw [R5PointAnchor.code,b.forest];exact ELimit.cols _
    obtain rfl := R5PointAnchor.code_inj (TBMSY.BTBMS.NER.Raw.Scope.cols_inj (r.cols.trans e.symm))
    exact ⟨m,l,b.equal,b.fixed⟩
  | succ h ih =>
    have m : 2 ∈ t.val.val := by rw [r.word];exact List.mem_append_left _ q.has
    have l : 0 < (F y).columns.length := by rw [r.cols,size];omega
    apply pairSup r.flat.peak r.flat.size (active r.cols) m l
    intro n
    induction n with
    | zero => exact ih q (r.first q)
    | succ n k => exact ih k (r.next q n)
end
end R5ZChain.HZY.Zero
