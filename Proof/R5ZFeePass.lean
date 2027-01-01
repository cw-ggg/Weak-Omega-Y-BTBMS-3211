import R5ZFeeDue
/-! 在相等的转交列上剥离共同前账。保留整份原料，只有下一位仍在底树里才固定末低价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee
open OY OY.Projection OY.Physical
open OmegaY.Normalization.Scale
open Failure (LastPaid)
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {h H : Addr}
    {x y i q m j n : ℕ} {ok : Addr → Prop} {X Y : List ℕ} {R : Receipts α}

namespace Receipts

theorem shared (a : R.Accepted A) (b : Inside A q x) (b' : Inside A q y)
    (v : Trace (col A x) x ok X) (z : Trace (col A y) y ok X)
    (e : X ≠ []) (l : ∀ i ∈ X, i < q) (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k) :
    ∃ P m H, Early (R.name q) P ∧ Desc P ∧ m < q ∧ ok H ∧
      LastPaid A x m H ∧ LastPaid A y m H ∧
      R.paid A x ok X = credit P (R.final A x m H) ∧
      R.paid A y ok X = credit P (R.final A y m H) := by
  induction X generalizing ok with
  | nil => contradiction
  | cons i X ih =>
    obtain ⟨lt,pr⟩ := List.forall_mem_cons.mp l
    by_cases n : X = []
    · subst X
      obtain ⟨h,s,h0,p⟩ := trace_last v up
      obtain ⟨g,t,_,p'⟩ := trace_last z up
      obtain rfl := Option.some.inj (s.symm.trans t)
      exact ⟨[],i,h,by simp [Early],.nil,lt,h0,p,p',R.paid_last s _,R.paid_last s _⟩
    cases v with
    | @cons _ _ h _ v w =>
      cases z with
      | cons z u =>
        obtain rfl := Option.some.inj ((head_pick (A.fits _) v).symm.trans (head_pick (A.fits _) z))
        obtain ⟨P,m,H,bp,dp,lm,t,k,k',y1,y2⟩ := ih w u n pr
          (fun ⦃_ _⦄ hv le => ⟨up hv.1 le,hv.2.trans_le le⟩)
        let r := mark i (R.nominal A q i h)
        have t' : Desc [r] := by simp [Desc]
        have s := head_pick (A.fits _) v
        refine ⟨credit [r] P,m,H,?_,credit_desc t' dp,lm,t.1,k,k',?_,?_⟩
        · intro c h
          rcases credit_mem h with f|f
          · obtain rfl := List.mem_singleton.mp f
            exact Sheet.nominal_early a (Table.loc v.bit) lt _
          exact bp c f
        · rw [paid_step _ s n,y1,R.toSheet.nominal_eq (Table.loc v.bit) lt b,credit_assoc t']
        rw [paid_step _ s n,y2,R.toSheet.nominal_eq (Table.loc v.bit) lt b',credit_assoc t']

theorem pass (a : R.Accepted A) (b : Inside A q x) (b' : Inside A q y)
    (next : Inside A q (x+1)) (next' : Inside A q (y+1))
    (v : Trace (col A x) x ok X) (z : Trace (col A y) y ok X)
    (e : X ≠ []) (l : ∀ i ∈ X, i < q) (up : ∀ ⦃g k⦄, ok g → g ≤ k → ok k)
    (k : LastPaid A x m H) (j : ℕ) (later : q ≤ j)
    (pay : 0 < H.deg → cutTail (R.name q) (R.owed x m H) ≤ cutTail (R.name j) (R.owed y m H)) :
    cutTail (R.name q) (R.paid A x ok X) ≤ cutTail (R.name j) (R.paid A y ok X) := by
  obtain ⟨P,u,g,early,_,t,_,g1,_,p1,p2⟩ := shared a b b' v z e l up
  obtain ⟨rfl,rfl⟩ := g1.unique k
  have w := R.mono.monotone later
  rw [p1,p2,Failure.Bill.credit_compare early w,final,final]
  by_cases h : g.deg = 0
  · have r := (Table.loc g1.paid.1).root.trans_lt t
    rw [if_pos h,if_pos h,Sheet.settle_live _ r b next,Sheet.settle_live _ r b' next']
    have y : Early (R.name q) [mark u (R.old A q g)] := by
      intro v m
      obtain rfl := List.mem_singleton.mp m
      exact ((Sheet.old_limit a q g).trans_lt (R.mono r)).not_ge
    rw [early_fixed y,early_fixed (Failure.Bill.earlier y w)]
  rw [if_neg h,if_neg h]
  exact pay (Nat.pos_of_ne_zero h)

end Receipts

variable {d : ℕ} {g : Addr}

theorem lives (w : Failure.First A q d j) (o : A.Ordered) (p : A g q (q+d))
    (t : q < x) (z : x ≤ j) : Inside A q x ∧ Inside A q (x+d) := by
  have l := (w.within o).2
  exact ⟨.inr (interval o (.inr ⟨_,p⟩) t (by omega)),
    .inr ((show A.BelowCol q (q+d) from ⟨_,p⟩).trans
      (w.all_inside o p (by omega) (by omega)))⟩

theorem live_next (w : Failure.First A q d j) (o : A.Ordered) (p : A g q (q+d))
    (t : q < x) (z : x < j) : Inside A q (x+1) ∧ Inside A q (x+d+1) := by
  rw [show x+d+1 = x+1+d by omega]
  exact lives w o p (by omega) z

end
end R5Z.Fee
