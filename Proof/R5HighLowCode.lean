import R4Search
import CoverWindow
import OneYTruth.OmegaPTO.StaticOrigin

/-! 固定带与可平移的尾键。D 表示尺度数减一。 -/
set_option autoImplicit false
namespace R5HighLow
open WeakE WeakE.Cover WordPrice

abbrev Price (D : ℕ) := ℕ × Key D
variable {D p x c b : ℕ} {q r : Price D}

def ending (z : Key D) : List Letter := if z 0 = ⊤ then [star D] else code z

def cost (q : Price D) := List.replicate q.1 (star D) ++ ending q.2

def Bound (q : Price D) (p : ℕ) : Prop := q.1 ≤ p ∧ ∀ i v, q.2 i = WithTop.some v → v ≤ p

theorem Bound.mono (bd : Bound q p) (h : p ≤ x) : Bound q x :=
  ⟨bd.1.trans h,fun i v e => (bd.2 i v e).trans h⟩

def shifted (f : ℕ → ℕ) (q : Price D) : Price D := (q.1,rename f q.2)

theorem shifted_id (q : Price D) : shifted id q = q := by simp [shifted,rename_id]

theorem frozen (h : Bound q p) (l : p < c) : shifted (slide x c b) q = q := by
  refine Prod.ext rfl (funext fun i => ?_)
  change WithTop.map (slide x c b) (q.2 i) = q.2 i
  cases e : q.2 i using WithTop.recTopCoe with
  | top => rfl
  | coe v => simp [slide, OmegaY.Expansion.copiedKeyColumn, (h.2 i v e).trans_lt l]

theorem cost_slide (x c b : ℕ) (q : Price D) : cost (shifted (slide x c b) q) =
    (cost q).map (LetterHeight.move c (b*(x-c))) := by
  have m : LetterHeight.move c (b*(x-c)) (star D) = star D := rfl
  have iff : rename (slide x c b) q.2 0 = ⊤ ↔ q.2 0 = ⊤ := by
    change WithTop.map (slide x c b) (q.2 0) = ⊤ ↔ _
    cases q.2 0 using WithTop.recTopCoe <;> simp
  simp only [cost,shifted,ending,iff,List.map_append,List.map_replicate,m]
  split
  · rw [List.map_singleton,m]
  · rw [LetterBridge.code_slide]

theorem end_ne (z : Key D) : ending z ≠ [] := by
  unfold ending
  split <;> simp [code]

theorem cost_ne (q : Price D) : cost q ≠ [] := by simp [cost,end_ne]

theorem finite_lt {z : Key D} (h : z 0 ≠ ⊤) : code z < [star D] := by
  rw [code,List.ofFn_succ,List.cons_lt_cons_iff]
  exact .inl (WithBot.coe_lt_coe.mpr (Prod.Lex.right D (lt_top_iff_ne_top.mpr h)))

theorem ending_le (z : Key D) : ending z ≤ [star D] := by
  unfold ending
  split
  · exact le_rfl
  · exact (finite_lt ‹_›).le

theorem prepend_le (w : List Letter) {s t : List Letter} (le : s ≤ t) : w ++ s ≤ w ++ t := by
  induction w with
  | nil => exact le
  | cons a w ih => exact List.cons_le_cons _ ih

theorem top_bound (q : Price D) : cost q ≤ List.replicate (q.1+1) (star D) := by
  rw [cost,List.replicate_succ']
  apply prepend_le
  exact ending_le _

theorem cost_desc (q : Price D) : Desc (cost q) := by
  have e : Desc (ending q.2) := by
    unfold ending
    split
    · exact List.pairwise_singleton _ _
    · exact code_desc _
  have bd : ∀ l ∈ ending q.2, l ≤ star D := by
    have h := ending_le q.2
    generalize ending q.2 = w at h e ⊢
    cases w with
    | nil => simp
    | cons a w =>
      have l : a ≤ star D := le_of_not_gt fun l =>
        h.not_gt (List.cons_lt_cons_iff.mpr (.inl l))
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact l
      · exact ((List.pairwise_cons.mp e).1 _ ht).trans l
  rw [cost,Desc,List.pairwise_append]
  refine ⟨?_,e,?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · intro a ha t ht
    rw [(List.mem_replicate.mp ha).2]
    exact bd t ht

theorem cost_valid (bd : Bound q p) (h : p < x) :
    ∀ a ∈ cost q, a ≠ ⊥ ∧ Valid x a := by
  have ok : star D ≠ ⊥ ∧ Valid x (star D) := ⟨WithBot.coe_ne_bot,.inl rfl⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · rwa [(List.mem_replicate.mp ha).2]
  unfold ending at ha
  split at ha
  · rwa [List.mem_singleton.mp ha]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨WithBot.coe_ne_bot,?_⟩
    change q.2 i = ⊤ ∨ q.2 i < (x : WithTop ℕ)
    by_cases e : q.2 i = ⊤
    · exact .inl e
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp e
    exact .inr (hv.symm.trans_lt (WithTop.coe_lt_coe.mpr ((bd.2 _ v hv.symm).trans_lt h)))

theorem ending_mono {s t : Key D} (le : s ≤ t) : ending s ≤ ending t := by
  by_cases h : t 0 = ⊤
  · rw [show ending t = [star D] by simp [ending,h]]
    exact ending_le _
  have a : s 0 ≠ ⊤ := by
    intro eq
    rcases le.eq_or_lt with rfl|⟨i,hi,lt⟩
    · exact h eq
    cases i using Fin.cases with
    | zero => rw [eq] at lt; exact not_top_lt lt
    | succ i => exact h ((hi 0 (Fin.succ_pos _)).symm.trans eq)
  simpa only [ending,if_neg h,if_neg a] using code_strict.monotone le

theorem cost_mono (same : q.1 = r.1) (le : q.2 ≤ r.2) : cost q ≤ cost r := by
  rw [cost,cost,same]
  apply prepend_le
  exact ending_mono le

theorem cost_lt (sorted : Monotone (fun i => q.2 i))
    (lt : q.1 < r.1 ∨ q.1 = r.1 ∧ q.2 < r.2) : cost q < cost r := by
  rcases lt with h|⟨h,l⟩
  · refine (top_bound q).trans_lt ?_
    rw [cost,← Nat.add_sub_of_le (show q.1+1 ≤ r.1 from h),List.replicate_add (q.1+1),List.append_assoc]
    have ne : List.replicate (r.1-(q.1+1)) (star D) ++ ending r.2 ≠ [] := by simp [end_ne]
    obtain ⟨a,w,e⟩ := List.exists_cons_of_ne_nil ne
    rw [e]
    have l := List.Lex.append_left (· < ·) (List.nil_lt_cons a w)
      (List.replicate (q.1+1) (star D))
    rw [List.append_nil] at l
    exact l
  have a : q.2 0 ≠ ⊤ := by
    intro e
    obtain ⟨i,_,li⟩ := l
    have m : q.2 0 ≤ q.2 i := sorted (Fin.zero_le i)
    rw [e] at m
    exact li.not_ge (le_top.trans m)
  rw [cost,cost,h,ending,if_neg a,ending]
  apply List.Lex.append_left (· < ·)
  split
  · exact finite_lt a
  · exact code_strict l
end R5HighLow
