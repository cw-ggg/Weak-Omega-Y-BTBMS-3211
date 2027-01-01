import R5ZFeeFirstRaw
/-! 对星号整词连同越表空记录，移动第一副列及第二判别位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g : Addr}
local notation "μ" => push q d

theorem raised_copy (p : 0 < q) (m : ℕ) (h : Addr) : (raisedOne m h).map (μ) = raisedOne (μ m) (h.map (μ)) := by
  have k : (h.map (μ)).q = μ h.q := by
    cases h with
    | sky => exact (push_left p).symm
    | tip => rfl
  rw [raisedOne.eq_def,raisedOne.eq_def,k]
  simp only [(pushMono q d).lt_iff_lt]
  split
  · simp only [Fee.initial,Addr.deg_map];split <;> rfl
  cases h <;> rfl

theorem mirror_copy (p : 0 < q) (k : q ≤ f) (m : ℕ) (h : Addr) :
    (mirror f m h).map (moved q d) = mirror (f+d) (μ m) (h.map (μ)) := by
  simp only [mirror,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,push_right k,ground_map p,raised_copy p]

theorem limit_copy (p : 0 < q) (k : q ≤ f) (m : ℕ) (h : Addr) :
    moveWord q d (limit f m h) = limit (f+d) (μ m) (h.map (μ)) := by
  rw [moveWord,limit,List.map_cons,mirror_copy p k]
  simp only [limit,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,ground_map p,
    push_right (k.trans (Nat.le_succ f)),Nat.add_right_comm f 1 d]

variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b

theorem every_copy (u : q < x) : records B (x+d) = (records A x).map (moved q d) := by
  rcases lt_or_ge x (q+d+1) with v|v
  · exact record_slide w.slide u v
  have empty : ∀ (T : Table) (j : ℕ), T.n ≤ j → records T j = [] := fun _ _ l =>
    List.eq_nil_iff_forall_not_mem.mpr fun _ y => l.not_gt (Table.bound ((has _).mp y).bit)
  rw [empty A x (by omega),empty B (x+d) (by omega),List.map_nil]

theorem after_copy (u : q ≤ f) : after B (f+d) = moveWord q d (after A f) := by
  unfold moveWord
  apply List.ext_getElem
  · simp only [List.length_map,after_len];omega
  intro i y k
  rw [actual y,List.getElem_map,real,every_copy w a b (by omega : q < f+1+i)]

theorem test_copy (p : 0 < q) (u : q ≤ f) (m : ℕ) (h : Addr) :
    after B (f+d) < limit (f+d) (μ m) (h.map (μ)) ↔ after A f < limit f m h := by
  rw [after_copy w a b u,← limit_copy p u m h]
  exact (map_strict (map_strict (moved_strict q d))).lt_iff_lt

theorem record_mirror (p : 0 < q) (u : q ≤ f) (m : ℕ) (h : Addr) {t : ℕ} (l : 0 < t) :
    records B (f+d+t) = mirror (f+d) (μ m) (h.map (μ)) ↔ records A (f+t) = mirror f m h := by
  rw [Nat.add_right_comm f d t,every_copy w a b (by omega : q < f+t),← mirror_copy p u m h]
  exact (map_strict (moved_strict q d)).injective.eq_iff
end
end R5Z.Fee
