import R5ZSelfReverseSplit
/-! §1.3 反向的有限筛消元。只有实际两块下降模型存在的部分才要给出转移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZSelfReverse
open R5ZHZYCover (Screen)
open R5ZFullPairRank.Height (relation)
open R5ZSelfPeak (row strong)
open R5ZSelfRank (Local src dst)
open R5ZSelfWindow (Run read)
open OmegaY.PTO (rho)
open R5TriProbe (R)
open Ordinal
open R5Translator (EqualRank)
open R5ZSelfReadY (original)
open R5ZSelfPassBT (B₀)
noncomputable section
variable {n m k : ℕ} {F : Fin m → Screen}

abbrev Piece (n : ℕ) (S : Screen) := Tracks (relation (part n S).order) n

attribute [local instance] order

theorem survivor (h : Covers (n+1) F) : ∃ i, FailsTwo (part (n+1) (F i)) ∧
    ∀ t, Piece (n+1) (F i) t ↔ Routes (n+1) t := by
  obtain ⟨i,e⟩ := full_piece h
  refine ⟨i,full_fails e,fun t => ⟨fun p => supply (force_for (r:=relation (part (n+1) (F i)).order) e.ge p),?_⟩⟩
  exact fun a => supply_for (r:=relation (part (n+1) (F i)).order) (e.trans_le (force a))

theorem barrier (h : Covers (n+3) F) : ∃ i, FailsTwo (part (n+3) (F i)) ∧
    ∀ j ≤ n, ¬ Piece (n+3) (F i) (row j) := by
  obtain ⟨i,p,a⟩ := survivor (n:=n+2) h
  exact ⟨i,p,fun j u t => by have := width ((a _).mp t);omega⟩

def Patches (n : ℕ) := ∃ (m : ℕ) (f : Fin m → Screen), Covers n f ∧
  ∀ i, FailsTwo (part n (f i)) → ∃ j, Piece n (f i) (row j)

theorem split_iff : Patches (n+1) ↔ ∃ j, Routes (n+1) (row j) := by
  constructor
  · rintro ⟨m,f,h,q⟩
    obtain ⟨i,t,v⟩ := survivor h
    obtain ⟨j,p⟩ := q i t
    exact ⟨j,(v _).mp p⟩
  rintro ⟨j,p⟩
  let f : Fin 1 → Screen := fun _ => screen (n+1)
  have e : Covers (n+1) f := fun x h => ⟨0,(keep_iff _ x).mpr h⟩
  obtain ⟨i,_,v⟩ := survivor e
  refine ⟨1,f,e,fun _ _ => ⟨j,?_⟩⟩
  exact (v _).mpr p

theorem peak {s} (l : Local (gate (k+4)) s) : Run s k ↔ Patches (k+4) := by
  rw [endpoint l,split_iff]

theorem reverse : R dst ≤ rho src ↔ ∀ k, Patches (k+4) := by
  constructor
  · exact fun p k => split_iff.mpr (below_source.mp ((short _).trans_le p))
  intro p
  rw [←R5ZSelfWindow.cofinal]
  apply Ordinal.iSup_le
  intro k
  have t := below_source.mpr (split_iff.mp (p k))
  exact ((R5ZSelfWindow.increasing.monotone (show k ≤ k+3 by omega)).trans_lt
    (((lower (k+3)).trans (space _)).trans t)).le

theorem equality : EqualRank original B₀ ↔ ∀ k, Patches (k+4) := R5ZSelfPeak.remaining.trans reverse

theorem failure : rho src < R dst ↔ ∃ k, ¬ Patches (k+4) := by
  rw [←not_le,reverse,not_forall]

theorem miss (h : ¬ Patches (k+4)) : ¬ Run (read (k+4)) k := by
  intro a
  obtain ⟨m,_,p⟩ := obstruct a
  exact h (split_iff.mpr ⟨m,p⟩)

theorem next (a : ¬ Run (read (k+4)) k) (h : Covers (k+5) F) :
    ∃ i, FailsTwo (part (k+5) (F i)) ∧ ¬ Piece (k+5) (F i) strong := by
  obtain ⟨i,p,v⟩ := survivor (n:=k+4) h
  exact ⟨i,p,fun t => a (ordinary ((v _).mp t))⟩

theorem late (a : ¬ Run (read (k+4)) k) (l : k < n) (h : Covers (n+4) F) :
    ∃ i, FailsTwo (part (n+4) (F i)) ∧ ∀ t, Piece (n+4) (F i) t →
      ZeroY.ExprLt (OneY.Normalization.Machine.normalizeLarge strong)
        (OneY.Normalization.Machine.normalizeLarge t) := by
  obtain ⟨i,p,v⟩ := survivor (n:=n+3) h
  refine ⟨i,p,fun t b => (OneY.Normalization.Machine.normalizeLarge_lt _ _).mpr ?_⟩
  exact lt_of_not_ge fun u => a (ordinary (supply ((chain.monotone (by omega : k+5 ≤ n+4)).trans
    ((force ((v _).mp b)).trans u))))
end
end R5ZSelfReverse
