import R5ZChainContinueShift

/-! 从截点 5 计价。旧支以内无条件支付，剩余的切回 4 具有逐份同秩的真实写入。 -/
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
noncomputable section
variable {T V : Table} {i j p m n : ℕ} {x y z t : Cut}

abbrev place (i : ℕ) (T : Table) := Reach 5 T (Blocks.B 0 (i+1))

theorem forest (u : place i T) : Forest T := by
  have f : Forest (Blocks.B 0 (i+1)) := .full (arm_start i) (.nil (by rw [take_n,Blocks.shape];omega))
  unfold place at u
  generalize Blocks.B 0 (i+1) = W at u f
  induction u with
  | refl => exact f
  | tail _ e ih => exact ih (f.step e)

theorem last_row (i : ℕ) : place i (Blocks.B 0 i) := by
  have b := R5ZChainContinue.truncate (T:=Blocks.B 0 (i+1)) (x:=(Blocks.B 0 i).n)
    (d:=5) (by rw [Blocks.shape];omega) (by rw [Blocks.shape,Blocks.shape,Nat.succ_mul];omega)
  rw [Blocks.B,term_n,term_head] at b;exact b

theorem old (u : place i T) (b : wt 5 T ≤ wt 5 (Blocks.B 0 i)) : wt 4 T ≤ rho (row 0 i) := by
  rw [← (Segment.cut 0 i).2.1,reflects u (last_row i) (by decide : 4 ≤ 5)]
  exact (reflects u (last_row i) le_rfl).mp b

def lot (j : ℕ) (x : Cut) (n : ℕ) := Height.copies (Cap.prefixB j) (Cap.pair (j+1) (j-1)) (j+1) x n

structure Bill (j : ℕ) (T : Table) (x z : Cut) : Prop where
  tag : R x = wt 5 T
  word : code z = lot j x 0

theorem Bill.lower (b : Bill j T x z) : R (child C j) ≤ R z := by
  apply Zero.lower;rw [b.word,lot,Height.copies,TBMS.Native.Expr.columns]
  exact List.prefix_append _ _

theorem open_bill (l : 2 ≤ j) (h : rho (row 0 i) < R (child C j)) :
    ∃ x z, Bill j (Blocks.B 0 (i+1)) x z ∧ R z < R (child C (j+1)) := by
  obtain ⟨x,e⟩ := Height.obtain_rank h
  obtain ⟨z,p,f⟩ := Cap.initialized (g:=j-1) (by omega) (by omega) (e.trans_lt h) 0
  exact ⟨x,z,⟨e.trans (lower_exact i).symm,p⟩,f⟩

theorem Bill.write (b : Bill j T x z) (e : Edge 5 V T) :
    ∃ y, R y = wt 5 V ∧ ∀ n : ℕ, ∃ t : Cut, code t = lot j y n ∧ R t < R z := by
  obtain ⟨y,k⟩ := Height.obtain_rank ((lt_wt e).trans_eq b.tag.symm)
  exact ⟨y,k,fun n => Height.supply b.word (k.trans_lt ((lt_wt e).trans_eq b.tag.symm)) n⟩

theorem Bill.reply (b : Bill j T x z) (e : Edge 5 V T) : ∃ y t, Bill j V y t ∧ R t < R z := by
  obtain ⟨y,k,f⟩ := b.write e
  obtain ⟨t,u,l⟩ := f 0
  exact ⟨y,t,⟨k,u⟩,l⟩

theorem Bill.mark (b : Bill j T x z) (u : place i T) (w : T.n = p+1) (q : T.Peak p (bare 4 1) 4) :
    ∃ y, Order.succ (R y) = R x ∧ R y = wt 5 (T.take p) ∧ ∀ n : ℕ, ∃ t : Cut,
      code t = lot j y n ∧ R t < R z ∧ ∀ k ≤ n, wt (5+k*(p-4)) ((term q n).take (p+k*(p-4))) = R y := by
  have e : Edge 5 (T.take p) T := .take w q.left
  obtain ⟨y,k,f⟩ := b.write e
  refine ⟨y,by rw [k,b.tag,blocked w q (by decide) q.left],k,fun n => ?_⟩
  obtain ⟨t,v,h⟩ := f n
  exact ⟨t,v,h,fun _ r => (each q ((forest u).step e) r).trans k.symm⟩
end
end R5ZChainContinue
