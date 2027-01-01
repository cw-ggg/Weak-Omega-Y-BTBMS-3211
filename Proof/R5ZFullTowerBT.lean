import R5ZFullTowerBTExec
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

variable {E J d : Forest}

theorem inflate_range : inflate E = some J ↔ ∃ k, E = target k true ∧ J = table k := by
  constructor
  · intro eq;cases h : rawIndex E with
    | none => simp [inflate,h] at eq
    | some k =>
      have e := raw_iff.mp h
      rw [e,inflate_target] at eq
      exact ⟨k,e,(Option.some.inj eq).symm⟩
  rintro ⟨k,rfl,rfl⟩;exact inflate_target k

theorem deflate_range : deflate J = some E ↔ ∃ k, E = target k true ∧ J = table k := by
  constructor
  · intro eq;cases h : tableIndex J with
    | none => simp [deflate,h] at eq
    | some k =>
      have e := table_iff.mp h
      rw [e,deflate_table] at eq
      exact ⟨k,(Option.some.inj eq).symm,e⟩
  rintro ⟨k,rfl,rfl⟩;exact deflate_table k

theorem inflate_spec : inflate E = some J ↔ (∃ k, E = target k true) ∧ Inflate E J := by
  rw [inflate_range]
  constructor
  · rintro ⟨k,rfl,rfl⟩;exact ⟨⟨k,rfl⟩,(passes k).1⟩
  rintro ⟨⟨k,rfl⟩,a⟩;exact ⟨k,rfl,(inflate_iff _ _).mp a⟩

theorem deflate_spec : deflate J = some E ↔ (∃ k, J = table k) ∧ Deflate J E := by
  rw [deflate_range]
  constructor
  · rintro ⟨k,rfl,rfl⟩;exact ⟨⟨k,rfl⟩,(passes k).2⟩
  rintro ⟨⟨k,rfl⟩,a⟩;exact ⟨k,(deflate_iff _ _).mp a,rfl⟩

theorem inverse : inflate E = some J ↔ deflate J = some E := by rw [inflate_range,deflate_range]

def inflateHead (d : Forest) : Option Forest :=
  let E := decodeHead d
  if encodeHead E = d then inflate E else none

def deflateHead (J : Forest) : Option Forest := (deflate J).map encodeHead

theorem inflate_head (k : ℕ) : inflateHead (headB k true) = some (table k) := by
  rw [inflateHead,decoded,R5ZFullPairRank.encoded,if_pos rfl,inflate_target]

theorem deflate_head (k : ℕ) : deflateHead (table k) = some (headB k true) := by
  rw [deflateHead,deflate_table,Option.map_some,R5ZFullPairRank.encoded]

theorem head_range : inflateHead d = some J ↔ ∃ k, d = headB k true ∧ J = table k := by
  constructor
  · unfold inflateHead;dsimp only;split
    · next e =>
      intro a;obtain ⟨k,h,rfl⟩ := inflate_range.mp a
      rw [h,R5ZFullPairRank.encoded] at e;exact ⟨k,e.symm,rfl⟩
    intro a;contradiction
  rintro ⟨k,rfl,rfl⟩;exact inflate_head k

theorem inverse_head : inflateHead d = some J ↔ deflateHead J = some d := by
  rw [head_range,deflateHead,Option.map_eq_some_iff]
  constructor
  · rintro ⟨k,rfl,rfl⟩;exact ⟨_,deflate_table k,R5ZFullPairRank.encoded _ _⟩
  rintro ⟨E,h,rfl⟩;obtain ⟨k,rfl,rfl⟩ := deflate_range.mp h
  exact ⟨k,R5ZFullPairRank.encoded _ _,rfl⟩

theorem roundtrip (k : ℕ) :
    (inflate (target k true)).bind deflate = some (target k true) ∧
    (deflate (table k)).bind inflate = some (table k) ∧
    (inflateHead (headB k true)).bind deflateHead = some (headB k true) ∧
    (deflateHead (table k)).bind inflateHead = some (table k) := by
  simp only [inflate_target,deflate_table,inflate_head,deflate_head,Option.bind_some,and_self]
end R5ZFullTowerBT
