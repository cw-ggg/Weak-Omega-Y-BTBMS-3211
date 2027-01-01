import R5ZBareReversePower
/-! 每个正周期点都是 ε 点。两个周期给出固定前缀窗口内的严格余量。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5ZHZYCut
open R5PointAnchor (code bare child)
open R5TriProbe (R)
open R5Global.Layers.Eps (Dense High)
open R5ZHZYBare (Q)
open Ordinal
noncomputable section

theorem body_ok (n : ℕ) (c : Column) (h : c ∈ body n) : c ≠ .nil ∧ c ≠ bare 1 := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  constructor <;> intro e <;> have a := congrArg Column.entries e <;>
    rw [entries_physical] at a <;> cases a

theorem period_ok (n i : ℕ) (c : Column) (h : c ∈ period n i) : c ≠ .nil ∧ c ≠ bare 1 := by
  rcases List.mem_cons.mp h with rfl|h
  · constructor <;> intro e <;> have a := congrArg Column.entries e <;>
      rw [entries_physical] at a <;> have b := congrArg List.length a <;> simp [baseRow,bare,Column.entries] at b
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  rw [raise_physical 0]
  constructor <;> intro e <;> have a := congrArg Column.entries e <;>
    rw [entries_physical] at a <;> cases a

theorem fixed_power (n k : ℕ) : ω ^ R (child (W n) (k+1)) = R (child (W n) (k+1)) := by
  apply (R5ZFan.leaf_iff _).mp
  constructor
  · rw [R5ZFan.strong_raw,R5Global.Layers.Eps.DeepB,R5Global.Ordinary.Clean,powers,base,
      List.cons_append,List.tail_cons]
    have ok (c : Column) (m : c ∈ body n ++ (List.range (k+1)).flatMap (period n)) :
        c ≠ .nil ∧ c ≠ bare 1 := by
      rcases List.mem_append.mp m with p|p
      · exact body_ok n c p
      obtain ⟨i,_,h⟩ := List.mem_flatMap.mp p
      exact period_ok n i c h
    exact ⟨⟨⟨_,rfl⟩,fun h => (ok _ h).1 rfl⟩,fun c h => ok c h⟩
  intro e
  have a := powers n (k+1)
  rw [code,e,R5ZFan.rootBT,R4Validity.enc_node,TBMSY.Band.list_columns,base,
    List.range_eq_range',List.range'_succ,List.flatMap_cons] at a
  have b := congrArg List.length a
  simp [period] at b

abbrev slot (n : ℕ) := child (W n) 2

theorem space (n : ℕ) : R (Q n) < R (slot n) :=
  ((ext_iff.mp (inside_power n 0)).1).trans_lt (R5PointAnchor.increasing (liveW n) (by decide : 1 < 2))
end
end R5ZBareReverse
