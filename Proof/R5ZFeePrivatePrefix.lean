import R5ZFeeContinued
/-! 私段以前的开前缀。新行只能向上归入旧 q 低位，不能归入更晚根自己的组底。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
local notation "μ" => push q d

theorem posted_before (M : Sheet α) (b : A g m x) (u : H ≤ g) :
    cashAt M A x (front A x H) = reduce (before M A x H) :=
  normal_at _ _ (fun _ y k => ((at_front.mp y).2.trans_le u).not_ge (k.high b))

theorem prior_at (R : Receipts α) (p : LastPaid A x m g) :
    prior R A x = credit (reduce (before R.toSheet A x g))
      (if g.deg = 0 then [R.settleLow A x g] else []) := by
  have h := posted_before R.toSheet p.paid.1 le_rfl
  rw [prior,end_row p,account,List.flatMap_append,reduce_split,← h]
  by_cases e : g.deg = 0 <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
    posted,p,if_true,e,if_false,List.map_cons,List.map_nil,id_eq,reduce,credit_nil] <;> rfl

theorem early_move (p : Pricing A B q d h R T f read) (c : CopyAt A B q d x)
    (l : x ≤ q+d) (b : A g m x) (u : H ≤ g) (v : H.Valid) (k : H.q ≠ q) :
    reduce (before T.toSheet B (x+d) (H.map (μ))) = (reduce (before R.toSheet A x H)).map (letter f) := by
  have sm := shiftMono q d
  have y := p.copy.slide.carry (Nat.lt_succ_of_le l) b
  rw [push_right c.root.left.le] at y
  rw [← posted_before _ y (sm.monotone u),← posted_before _ b u]
  let m' := fun a : Row => decide (a.1 < H.map (μ))
  let M := posted T.toSheet B (x+d)
  have rates := sheet_rates p.copy c l p.accept p.order (fun ⦃_ _ _ _ _⦄ => p.current c l)
  have erase := filter_reduce ((rows_asc B (x+d)).filter m')
    (fun a => (M a).map id) (old A x q d) (by
      intro a t n _ z
      obtain ⟨a',y⟩ := List.mem_filter.mp t
      obtain ⟨j,P,G,r⟩ := group_at p.copy.slide p.copy.anchored (Nat.lt_succ_of_le l) c a' n
      obtain ⟨s,v0,rfl⟩ := List.mem_map.mp z
      obtain ⟨u',v',h'⟩ := rates.smaller r p.copy l n s v0
      have le : j.1 ≤ H := (r.rounded.iff_le (pushMono q d) v).mp (of_decide_eq_true y).le
      have ne : j.1 ≠ H := fun eq => k (by rw [← eq,r.low,Addr.q_tip])
      have bound : a.1 ≤ G := r.kind.elim (fun e => e.le) (fun e => e.1.le)
      exact ⟨move q d j,List.mem_filter.mpr ⟨moved_mem c r.src,decide_eq_true (sm (le.lt_of_ne ne))⟩,
        bound.trans_lt r.bound,_,List.mem_map_of_mem v',h'⟩)
  have step : cashAt T.toSheet B (x+d) ((rows B (x+d)).filter m') =
      cashAt T.toSheet B (x+d) (((rows A x).map (move q d)).filter m') := by
    unfold cashAt account
    rw [erase,← images c,List.filter_filter,List.filter_filter];simp only [Bool.and_comm];rfl
  have eq : m' ∘ move q d = fun a => decide (a.1 < H) := by
    funext a;simp only [m',Function.comp_apply,move,sm.lt_iff_lt]
  rw [front,step,List.filter_map,eq]
  exact Rates.copy_blocks (p.aligned c l) (fun _ => strictMono_id) (fun _ => strictMono_id)
    (letter_strict p.localFee.rename.strict) (fun _ _ => rfl) _ (fun _ e => (List.mem_filter.mp e).1)
end
end R5Z.Fee
