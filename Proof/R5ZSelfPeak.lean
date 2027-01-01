import R5ZSelfPeakErase
/-! §1.3 自返例的一向绝对秩界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSelfPeak
open OneY.Normalization OneY.Numeric
open OmegaY.PTO (rho)
open R5ZSelfRank (src dst marker)
open R5ZSelfWindow (line read part ruler Run below increasing)
open R5TriProbe (R)
open R5Translator (EqualRank)
open R5ZSelfReadY (original)
open R5ZSelfPassBT (B₀)
open R5Series.Figure.Gate (root_positive)
open Ordinal

theorem row_le (n : ℕ) : rank (row n) ≤ R (line (n+3)) := bound (starts n)

theorem row_lt (n : ℕ) : rank (row n) < R (line (n+4)) := (row_le n).trans_lt
  (increasing (Nat.lt_succ_self _))

theorem upper : rho src ≤ R dst := by
  rw [←value]
  apply rank_le_of_children
  intro t g
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp g
  exact (row_le n).trans_lt (below _)

theorem remaining : EqualRank original B₀ ↔ R dst ≤ rho src := by
  rw [R5ZSelfRank.equal];exact ⟨Eq.ge,fun h => le_antisymm upper h⟩

theorem part_le (k : ℕ) : rho (part k) ≤ rho (read (k+4)) := by
  rw [R5ZSelfWindow.part,calibration,R5ZSelfWindow.readValue]
  exact (isNormal_mul_right (root_positive 0)).monotone (row_le (k+1))

theorem markerCovered (k n : ℕ) (l : k+5 ≤ n) : rho (part k) < rho (read n) :=
  (part_le k).trans_lt (R5ZSelfWindow.readInc (by omega : k+4 < n))

theorem run (k n : ℕ) (l : k+4 ≤ n) : Run (read n) k ↔ (read n).val.val < marker := by
  rw [←R5ZSelfWindow.runIff,R5ZSelfWindow.hit,and_iff_right
    ((part_le k).trans (R5ZSelfWindow.readInc.monotone l)),R5Global.less,R5ZSelfWindow.word]

theorem test : EqualRank original B₀ ↔ ∀ n, (read n).val.val < marker := by
  rw [remaining,←(isNormal_mul_right (root_positive 0)).strictMono.le_iff_le,
    ←R5ZSelfWindow.value,←R5ZSelfWindow.readSup]
  constructor
  · intro g n
    have h := (R5ZSelfWindow.readInc (Nat.lt_succ_self n)).trans_le
      ((Ordinal.le_iSup (fun i => rho (read i)) (n+1)).trans g)
    exact R5ZSelfWindow.word ▸ (R5Global.less _ _).mp h
  intro p;apply Ordinal.iSup_le;intro n
  exact ((R5Global.less _ _).mpr (by rw [R5ZSelfWindow.word];exact p n)).le

theorem diagonal : EqualRank original B₀ ↔ ∀ k, Run (read (k+4)) k := by
  refine ⟨fun h k => (run _ _ le_rfl).mpr (test.mp h _),?_⟩
  exact fun h => R5ZSelfWindow.runTest.mpr (fun k => ⟨_,h k⟩)

theorem separation : rho src < R dst ↔ ∃ k, ¬ Run (read (k+4)) k := by
  rw [lt_iff_le_and_ne,and_iff_right upper,ne_eq,←R5ZSelfRank.equal,diagonal,not_forall]

end R5ZSelfPeak
