import R5ZFeeGateTrial
/-! 首后裔在严格判别内保持可见。此处不要求整张表的隐藏标记已经读完。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d x i u v m f y : ℕ} {g h : Addr}

theorem owner_none (a : A ground u (u+1)) (l : m < u) (t : records A (u+1) < signal u m) :
    ∀ i h, ¬ Owner A i (u+1) h := by
  intro i h y
  obtain ⟨d,H,b,k,_⟩ := owner_iff.mp y
  have w := d.2 ⟨_,a⟩
  have c := le_antisymm (signal_open a l t (l.le.trans w) b.paid.1) (ground_le (Table.valid b.paid.1))
  rw [c] at k;exact Nat.lt_irrefl _ k

theorem signal_visible (a : A ground u (u+1)) (l : m < u) (t : records A (u+1) < signal u m)
    (r : u+1 < v) (stop : ℕ → ℕ) : (bodySites A stop u v).head? = some (u+1) := by
  have k : ¬ Skipped A u (pricePlus A) stop (u+1) := by
    rintro ⟨j,b,c,_,z⟩
    have e := c.elim Eq.le (fun h => h.left.le)
    have eq : j = u+1 := by omega
    subst j
    rcases z with ⟨i,h,_,_,_,t0⟩|⟨i,_,_,_,_,_,t0⟩ <;> exact owner_none a l t _ _ t0
  rw [bodySites,show v-(u+1) = (v-(u+2))+1 by omega,List.range'_succ,List.filter_cons,
    if_pos (decide_eq_true k)];rfl

theorem tag_before (k : A.Same B x) (a : u+1 < x) (b : m < x) (v : ℕ) :
    bodyTag A m u v = bodyTag B m u v := by
  have t : pathOf A m = pathOf B m := by
    apply List.Pairwise.eq_of_mem_iff (path_sorted _ _) (path_sorted _ _)
    intro i
    rw [path_mem,path_mem]
    refine and_congr_right fun t => ?_
    rw [enabled,enabled,k (t.trans b),k b]
  simp only [bodyTag,bodyNames,t,k a]

variable {γ β ν : Type} [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}

def EqualFill (A : Table) (D E : Fill γ β ν) (m u v : ℕ) :=
  let a := D m u v (u+1)
  let b := E m u v (u+1)
  a.tail = b.tail ∧ ((bodyTag A m u v).isSome → a.core = b.core ∧ a.low = b.low ∧ a.more = b.more)

theorem read_before (k : A.Same B x) (b : m < u) (l : v ≤ x)
    (a : u+1 < v → A ground u (u+1) ∧ records A (u+1) < signal u m ∧ EqualFill A D E m u v) :
    readBundle A (priceStop A) D m (u,v) = readBundle B (priceStop B) E m (u,v) := by
  rcases lt_or_ge (u+1) v with t|t
  · obtain ⟨z,r,y,h⟩ := a t
    have n := t.trans_le l
    have z' := (k n).mp z
    have r' := (records_before k n).symm.trans_lt r
    simp only [readBundle,signal_visible z b r t,signal_visible z' b r' t,Nat.add_sub_cancel,
      ← tag_before k n (b.trans (by omega)) v]
    cases e : bodyTag A m u v with
    | none => simp only [hasBody,y]
    | some i =>
      obtain ⟨c,d,e⟩ := h (by rw [e];rfl)
      simp only [hasBody,startTree,c,d,e,y]
  simp only [readBundle,bodySites,Nat.sub_eq_zero_of_le t];rfl
end
end R5Z.Fee.Pieces
