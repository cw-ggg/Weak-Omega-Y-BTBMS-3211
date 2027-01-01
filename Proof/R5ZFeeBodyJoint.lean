import R5ZFeeBodyTrial
/-! 保留实际虚拟表证书。高位首败时原词精确余列、试写两侧付款父字和试写直接头共用一次构造。 -/
set_option autoImplicit false
set_option maxHeartbeats 2550000
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table Outer
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B C : Table} {q d j : ℕ} {g : Addr} {word : Expr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {D : Fill γ β ν}

structure ActualTrial (word u v : Expr) (q d j : ℕ) (g : Addr) (n : ℕ) : Prop where
  old : word.val.take (q+d+1) = word.val.take (q+d) ++ [n+1]
  raised : u.val = word.val.take (q+d) ++ [n+2]
  left : Local (code u) q
  right : Local (code v) (q+d)
  width : (code u).n = q+d+1
  width' : (code v).n = q+d+d+1
  window : Window (code u) (code v) q d g
  certificate : ∃ H, ∃ p : (code u).Peak (q+d) H q, Virtual p (code v) ∧
    (code word).Same p.down (q+d+1)
  same : (code word).Same (code u) (q+d)
  start : Anchors (code u)
  finish : Anchors (code v)
  here : publicAt (code u) q
  gap : 0 < (pathGap (code v) q d).length
  rank : positionOf (code v) (q+d) = positionOf (code u) q + (pathGap (code v) q d).length
  older : body (code word) q < body (code u) q
  later : body (code v) (q+d) ≤ body (code word) (q+d)
  short : j < q+d → body (code v) (q+d) < body (code word) (q+d)

variable (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
include first top fee head use

theorem actual_trial : ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n := by
  obtain ⟨u,n,a,e,l,H,p,t⟩ := raise_word first
  obtain ⟨V,k,m⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (m (code_order u)).represent
  have w := window_of_first first (code_order word) top k t (code_order v)
  have b : (code v).n = q+d+d+1 := by simpa only [Nat.add_sub_cancel_left] using k.width
  have c : (code u).n = q+d+1 := by
    have o := Table.bound top.bit
    rw [code_n] at o ⊢
    change q+d < word.val.length at o
    change u.val.length = _
    rw [e,List.length_append,List.length_singleton,List.length_take];omega
  obtain ⟨y,z⟩ := target_payment first (code_order _) k t top.bit
  obtain ⟨high,q0⟩ := (relative head).at_public (code_order _) top.bit fee
  have l2 := q0.trans_lt w.last.earlier
  have same := (t.restrict (Nat.le_succ _)).trans p.down_same
  have su := (relative head).same same l2
  have here : publicAt (code u) q := use.imp_right (fun i => (same w.last.earlier).mp i)
  exact ⟨u,v,n,a,e,l,l.copy w.slide (by omega),c,b,w,⟨H,p,k,t⟩,same,su,su.same w.same l2,here,
    path_gap_pos w su q0 here high,position_root w,source_payment p t top.bit,y,z⟩

theorem joint_bodies (k : BodyReview (code word) q d j D)
    (pay : DueOld (code word) q (q+d) → Route (reading (code word) D) (code word) q (q+d)) :
    (∀ stop, RankedHigh (reading (code word) D) (code word) stop q d) ∧
    ∃ (u v : Expr) (n : ℕ), ActualTrial word u v q d j g n ∧
      ∀ (U V : Fill γ β ν), TrialBodies (code u) (code v) q d U V →
        HeadTrial (code u) (code v) q d (reading (code u) U) (reading (code v) V)
          (priceStop (code u)) (priceStop (code v)) := by
  refine ⟨original_high head first top fee use (k.raw (relative head) (code_order _)) pay,?_⟩
  obtain ⟨u,v,n,t⟩ := actual_trial first top fee head use
  refine ⟨u,v,n,t,?_⟩
  intro U V a
  obtain ⟨_,_,m,_⟩ := t.certificate
  exact a.heads t.window m t.width t.width' t.start (code_order _) t.left t.here
    ((relative head).at_public (code_order _) top.bit fee).1 first t.same (code_order _) top.bit
end
end R5Z.Failure.FeeStar
