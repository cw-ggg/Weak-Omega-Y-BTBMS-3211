import R5ZChainContinueWrite

/-! 把所有未付情形限制到一个具体动作。此前每一份都已支付，刚写入的新份是第一次失败。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
variable {T V : Table} {i j p n : ℕ} {x y z t : Cut}

def Funded (j : ℕ) (q : T.Peak p (bare 4 1) 4) (y : Cut) (n : ℕ) :=
  ∃ t : Cut, code t = lot j y n ∧ wt 4 (term q n) ≤ R t

structure Failure (i j : ℕ) (q : T.Peak p (bare 4 1) 4) (y : Cut) (n : ℕ) (t : Cut) : Prop where
  atRow : place i T
  last : T.n = p+1
  shape : Forest (T.take p)
  fromRow : wt 5 (Blocks.B 0 i) ≤ R y
  prior : R y < rho (row 0 i)
  label : R y = wt 5 (T.take p)
  copies : ∀ k ≤ n+1, wt (5+k*(p-4)) ((term q (n+1)).take (p+k*(p-4))) = R y
  before : ∀ k ≤ n, Funded j q y k
  word : code t = lot j y (n+1)
  budget : R t < R (child C (j+1))
  deficit : R t < wt 4 (term q (n+1))

def Break (i j : ℕ) := ∃ T : Table, ∃ p, ∃ q : T.Peak p (bare 4 1) 4, ∃ y n t, Failure i j q y n t

theorem pay_mark (v : ¬ Break i j) (u : place i T) (w : T.n = p+1) (q : T.Peak p (bare 4 1) 4)
    (r : wt 5 (Blocks.B 0 i) < wt 5 T) (b : Bill j T x z) (d : R z < R (child C (j+1)))
    (ih : ∀ y t, Bill j (T.take p) y t → R t < R z → wt 4 (T.take p) ≤ R t) : wt 4 T ≤ R z := by
  obtain ⟨y,e,k,h⟩ := b.mark u w q
  have l : wt 5 (Blocks.B 0 i) ≤ R y := Order.lt_succ_iff.mp (r.trans_eq (b.tag.symm.trans e.symm))
  have m : R y < rho (row 0 i) := k.trans_lt ((lt_wt (Edge.take w q.left)).trans_le
    ((monotone u le_rfl).trans_eq (lower_exact i)))
  have f : Forest (T.take p) := (forest u).step (.take w q.left)
  have paid (n : ℕ) : Funded j q y n := by
    induction n using Nat.strong_induction_on with
    | h n hn =>
      obtain ⟨t,g,a,c⟩ := h n
      refine ⟨t,g,?_⟩
      cases n with
      | zero => rw [term_zero];exact ih y t ⟨k,g⟩ a
      | succ n =>
        by_contra! bad
        exact v ⟨T,p,q,y,n,t,u,w,f,l,m,k,c,fun _ o => hn _ (Nat.lt_succ_of_le o),g,a.trans d,bad⟩
  rw [wt_limit q w le_rfl];apply Ordinal.iSup_le;intro n
  obtain ⟨t,g,a,_⟩ := h n
  obtain ⟨t',g',b'⟩ := paid n
  rw [R5PointAnchor.code_inj (g'.trans g.symm)] at b'
  exact b'.trans a.le

theorem pay (v : ¬ Break i j) (l : rho (row 0 i) < R (child C j)) (u : place i T)
    (b : Bill j T x z) (d : R z < R (child C (j+1))) : wt 4 T ≤ R z := by
  induction T using (R5Series.wf 5).induction generalizing x z with
  | h T ih =>
    rcases le_or_gt (wt 5 T) (wt 5 (Blocks.B 0 i)) with r|r
    · exact (old u r).trans (l.le.trans b.lower)
    have m : 5 < T.n := by
      by_contra! e;rw [wt_empty e] at r;exact r.not_ge zero_le
    rcases (forest u).split m with ⟨p,w,q,_⟩|⟨a,h,p,q,w,o,_⟩
    · have e : Edge 5 (T.take p) T := .take w q.left
      exact pay_mark v u w q r b d (fun _ _ k f => ih _ e (u.head e) k (f.trans d))
    rw [wt_limit q w (by omega : 4 ≤ p)]
    apply Ordinal.iSup_le;intro n
    have e := term_step q w o n
    obtain ⟨y,t,k,f⟩ := b.reply e
    exact (ih _ e (u.head e) k (f.trans d)).trans f.le

theorem advance (v : ¬ Break i j) (m : 2 ≤ j) (l : rho (row 0 i) < R (child C j)) :
    rho (row 0 (i+1)) < R (child C (j+1)) := by
  obtain ⟨x,z,b,d⟩ := open_bill m l
  rw [← (Segment.cut 0 (i+1)).2.1]
  exact (pay v l .refl b d).trans_lt d
end R5ZChainContinue
