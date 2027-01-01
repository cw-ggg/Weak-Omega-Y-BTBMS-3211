import R5ZChainBillOutside

/-! 第五列路径的公共坐标。取实际表的两个原生秩作为图，图外延为恒等。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open OmegaY.PTO (rho)
open Ordinal
noncomputable section
variable {T V : Table} {i j d e : ℕ} {α β : Ordinal.{0}}

abbrev Chart (T : Table) := ∃ i, place i T

theorem weaken (h : Reach d T V) (m : e ≤ d) : Reach e T V := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    apply ih.tail;cases h with
    | take w l => exact .take w (m.trans l)
    | copy w q l b c => exact .copy w q (m.trans l) b c

theorem Chart.joint (h : Chart T) (v : Chart V) : ∃ i, place i T ∧ place i V := by
  obtain ⟨i,p⟩ := h;obtain ⟨j,q⟩ := v
  refine ⟨i+j,p.trans (weaken (branch_path 0 (by omega)) (by decide)),
    q.trans (weaken (branch_path 0 (by omega)) (by decide))⟩

theorem Chart.edge (h : Chart T) (e : Edge 5 V T) : Chart V := by
  obtain ⟨i,p⟩ := h;exact ⟨i,p.head e⟩

theorem row_lt (i : ℕ) : rho (row 0 i) < rho (left 0) := by
  have e : (left 0).val.val ≠ [] := by rw [left_word];simp
  exact OmegaY.PTO.child_lt _ e _

theorem Chart.below (h : Chart T) : wt 4 T < rho (left 0) ∧ wt 5 T < rho (left 0) := by
  obtain ⟨i,p⟩ := h
  exact ⟨(monotone p (by decide : 4 ≤ 5)).trans_lt ((Segment.cut 0 _).2.1.trans_lt (row_lt _)),
    (monotone p le_rfl).trans_lt ((lower_exact i).trans_lt (row_lt i))⟩

theorem chart_range : (∃ T, Chart T ∧ wt 5 T = α) ↔ α < rho (left 0) := by
  constructor
  · rintro ⟨_,h,rfl⟩;exact h.below.2
  intro h
  rw [left,← Blocks.cofinal _ _ (by decide),Ordinal.lt_iSup_iff] at h
  obtain ⟨i,e⟩ := h
  obtain ⟨T,p,u⟩ := Segment.descend (e.le.trans_eq (lower_exact i).symm)
  exact ⟨_,⟨_,p⟩,u⟩

open scoped Classical in
def convert (α : Ordinal.{0}) : Ordinal.{0} :=
  if e : ∃ T, Chart T ∧ wt 5 T = α then wt 4 e.choose else α

theorem Chart.value (h : Chart T) : convert (wt 5 T) = wt 4 T := by
  have e : ∃ V, Chart V ∧ wt 5 V = wt 5 T := ⟨_,h,rfl⟩
  rw [convert,dif_pos e]
  obtain ⟨_,p,q⟩ := e.choose_spec.1.joint h
  rw [unique p q e.choose_spec.2]

theorem outside_value (l : rho (left 0) ≤ α) : convert α = α := by
  rw [convert,dif_neg (mt chart_range.mp l.not_gt)]

theorem strict : StrictMono convert := by
  intro α β l
  rcases lt_or_ge α (rho (left 0)) with h|h
  · obtain ⟨T,p,rfl⟩ := chart_range.mpr h
    rw [p.value]
    rcases lt_or_ge β (rho (left 0)) with g|g
    · obtain ⟨V,q,rfl⟩ := chart_range.mpr g
      obtain ⟨_,a,b⟩ := p.joint q
      rw [q.value,← not_le,reflects b a (by decide : 4 ≤ 5),← reflects b a le_rfl];exact l.not_ge
    rw [outside_value g];exact p.below.1.trans_le g
  rw [outside_value h,outside_value (h.trans l.le)];exact l
end
end R5ZChainBill
