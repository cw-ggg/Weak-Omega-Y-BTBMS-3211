import R5ZFeeLowRows
/-! 未满主点的原父实段 Q₀ 及低接在同父另收的 Q。保留谓词剥掉公开计费以前的裸行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {M : Sheet α}
    {keep : Addr → Bool}

/-- 同父原行实额按地址过滤，最后一低位可能借下一树的价。 -/
def hand (M : Sheet α) (A : Table) (x r : ℕ) (L : List Addr) :=
  cashAt M A x (L.map fun h => (h,r))

def lowPrior (M : Sheet α) (A : Table) (r : ℕ) (H : Addr) (keep : Addr → Bool) :=
  hand M A (r+1) r (((block A r (r+1)).filter (fun h => decide (h ≤ H.tip r 0))).filter keep)

def lowActual (M : Sheet α) (A : Table) (r x : ℕ) (keep : Addr → Bool) :=
  hand M A x r ((block A r x).filter keep)

theorem prior_span (a : A (H.tip r 0) r (r+1)) (k : keep (H.tip r 0) = true) :
    (((block A r (r+1)).filter (fun h => decide (h ≤ H.tip r 0))).filter keep) =
      lowerRows A r H keep ++ [H.tip r 0] := by
  apply (((block_sorted A r (r+1)).filter _).filter keep).eq_of_mem_iff
  · refine List.pairwise_append.mpr ⟨(front_sorted _ _ _).filter _,by simp,?_⟩
    intro i y j e
    obtain rfl := List.mem_singleton.mp e
    exact (row_bit.mp (List.mem_filter.mp y).1).2
  intro h
  rw [List.mem_filter,List.mem_filter,block_mem,decide_eq_true_eq,List.mem_append,lowerRows,
    List.mem_filter,row_bit,List.mem_singleton]
  constructor
  · rintro ⟨⟨p,u⟩,m⟩;exact u.lt_or_eq.imp_left fun l => ⟨⟨Table.root p.1,l⟩,m⟩
  rintro (⟨⟨v,b⟩,m⟩|rfl)
  · exact ⟨⟨direct_paid ((at_child a b.le).mp v),b.le⟩,m⟩
  exact ⟨⟨direct_paid a,le_rfl⟩,k⟩

theorem hand_last (M : Sheet α) (L : List Addr) (p : A h r x) (z : h.deg = 0)
    (l : ∀ a ∈ L, a < h) :
    hand M A x r (L ++ [h]) = credit (reduce (L.map (chargedRow M A x)))
      [if LastPaid A x r h then M.settleLow A x h else M.old A x h] := by
  classical
  have y : hand M A x r L = reduce (L.map (chargedRow M A x)) := by
    unfold hand
    rw [normal_at]
    · simp only [List.map_map,Function.comp_def,List.map_id_fun',id_eq]
    intro i t a
    obtain ⟨g,b,rfl⟩ := List.mem_map.mp t
    exact (l _ b).not_ge (a.high p)
  unfold hand cashAt account at y ⊢
  rw [List.map_append,List.flatMap_append,reduce_split,y]
  by_cases w : LastPaid A x r h <;> simp [posted,Sheet.nominal,w,z,reduce]

def lowStart (M : Sheet α) (A : Table) (r : ℕ) (H : Addr) (keep : Addr → Bool) :=
  reduce ((lowerRows A r H keep).map (chargedRow M A (r+1)))

theorem low_start (M : Sheet α) (u : LowLink A r x H ground) (k : keep (H.tip r 0) = true)
    (z : keep ground = false) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : A (H.tip r 0) r (r+1)) :
    lowActual M A r x keep = credit (lowStart M A r H keep)
      [if LastPaid A x r (H.tip r 0) then M.settleLow A x (H.tip r 0) else M.old A (r+1) (H.tip r 0)] := by
  have l : ∀ h ∈ lowerRows A r H keep, h < H.tip r 0 := fun _ y =>
    (row_bit.mp (List.mem_filter.mp y).1).2
  have e : ((lowerRows A r H keep).map (chargedRow M A x)) =
      (lowerRows A r H keep).map (chargedRow M A (r+1)) := by
    apply List.map_congr_left
    intro i y
    have b := (row_bit.mp (List.mem_filter.mp y).1).1
    unfold chargedRow Sheet.nominal
    rw [M.old_eq (Table.lt b) (.inr u.direct.1)]
  rw [lowActual,u.block_eq a (ground_gap p.paid.1 t) keep z k,hand_last M _ u.atRoot.bit rfl l,
    e,M.old_eq (show (H.tip r 0).q < r+1 from Nat.lt_succ_self _) (.inr u.direct.1)];rfl

theorem prior_start (M : Sheet α) (k : keep (H.tip r 0) = true)
    (a : A (H.tip r 0) r (r+1)) (b : A g r (r+1)) (t : H.tip r 0 < g) :
    lowPrior M A r H keep = credit (lowStart M A r H keep) [M.old A (r+1) (H.tip r 0)] := by
  have n : ¬ LastPaid A (r+1) r (H.tip r 0) := fun w => t.not_ge (w.high b)
  rw [lowPrior,prior_span a k,hand_last M (lowerRows A r H keep) a rfl
    (fun _ y => (row_bit.mp (List.mem_filter.mp y).1).2),if_neg n];rfl
end
end R5Z.Fee
