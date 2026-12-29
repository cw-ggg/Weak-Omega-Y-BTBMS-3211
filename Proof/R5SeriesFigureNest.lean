import R5SeriesFigurePeel

/-! 单出口闭段的任意嵌套。旧零父号第一代是一个特殊情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
variable {K j n : ℕ} {p q : Data}

inductive Inside (K : ℕ) : Data → Prop
  | start {p : Data} (s : Reach K p) : Inside K p
  | attach {j : ℕ} {p q : Data} (b : Last j p) (h : tierY p.1 = K) (t : Inside K q)
      (l : q.2 < p.2) : Inside K (plug j p q)

theorem Inside.matched (w : Inside K p) : Matched K p := by
  induction w with
  | start a => exact of_reach a
  | attach b h _ l ih => exact (insert b h ih l).1

theorem Inside.rank (w : Inside K p) : R5Translator.EqualRank p.1 p.2 := w.matched.rank

theorem repeat_eq (b : Last j p) (n : ℕ) :
    plug j p (next p n) = next p (n+1) := by
  apply Prod.ext
  · change Affine.step j p.1 (next p n).1 = _
    exact Affine.step_eq b n
  obtain ⟨K,a⟩ := b.path
  obtain ⟨y,x,rfl,t⟩ := host b a.good.tier.1
  rw [raw_next,raw_next]
  apply R4Validity.enc_injective
  exact (mount_code t (t.fixed n).ready).trans (t.next_code n).symm

theorem strict (b : Last j p) (n : ℕ) : (next p n).2 < p.2 := by
  obtain ⟨y,x,rfl,_,_,cs,_,cols⟩ := b.info
  have ne : code x ≠ .nil := by
    intro g;rw [g,TBMS.Native.Expr.columns] at cols;contradiction
  rw [raw_next]
  change (child x n).val.val < x.val.val
  rw [← rank_lt x (child x n)]
  exact R5PointAnchor.smaller ne n

theorem boundary (b : Last j p) (a : Reach K p) (n : ℕ) : Inside K (next p n) := by
  induction n with
  | zero => rw [b.zero];exact .start (.pre a b.wide)
  | succ n ih => rw [← repeat_eq b n];exact .attach b a.good.tier.1 ih (strict b n)

theorem of_domain (h : Domain p) : ∃ K, Inside K p := by
  rcases h with ⟨K,a⟩|⟨j,p,n,b,rfl⟩
  · exact ⟨_,.start a⟩
  obtain ⟨K,a⟩ := b.path
  exact ⟨K,boundary b a _⟩

def chain (j : ℕ) (p q : Data) : ℕ → Data :=
  Nat.rec (motive:=fun _ => Data) q (fun _ v => plug j p v)

theorem chain_step (j : ℕ) (p q : Data) (n : ℕ) : chain j p q (n+1) = plug j p (chain j p q n) := rfl

theorem repeats (b : Last j p) (a : Reach K p) (t : Inside K q) (h : q.2 < p.2) (n : ℕ) :
    Inside K (chain j p q n) ∧ (chain j p q n).2 < p.2 ∧
      (chain j p q n).1.length = n*j + q.1.length ∧
      (chain j p q n).2.cols.length = n*j + q.2.cols.length := by
  induction n with
  | zero => rw [Nat.zero_mul,Nat.zero_add,Nat.zero_add];exact ⟨t,h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,l,w,y⟩ := ih
    rw [chain_step,Nat.succ_mul]
    exact ⟨.attach b a.good.tier.1 u l,(insert b a.good.tier.1 u.matched l).2,
      by rw [length b u.matched,w];omega,by rw [measure b u.matched,y];omega⟩

end R5Series.Figure.Nest
