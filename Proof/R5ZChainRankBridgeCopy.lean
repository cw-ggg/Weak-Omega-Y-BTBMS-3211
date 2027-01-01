import R5ZChainRankBridgeLift

/-! 首四列的校正分列。原末峰为 G，降一后相邻两列相同，分列后仍相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Z.Letter
open R5Series (G minG)
variable {A B : Table} {i j d : ℕ} {h : Addr} {r : Option Addr}

theorem adjacent_clip (a : A.Peak (i+1) h i) : col A (i+1) = clip A i h h := by
  apply column_eq
  intro g t
  rcases lt_trichotomy t i with l|rfl|l
  · rw [clip_old l]
    exact ⟨fun b => ⟨(Table.branch a.bit l (a.high b).1).mp b,(a.high b).1⟩,
      fun b => (Table.branch a.bit l b.2).mpr b.1⟩
  · rw [clip_at];exact ⟨fun b => ⟨loc b,(a.high b).1⟩,fun b => Table.lower a.bit b.1 b.2⟩
  exact ⟨fun b => (l.not_ge (Nat.le_of_lt_succ (Table.lt b))).elim,by
    rintro (⟨b,_⟩|⟨e,_⟩)
    · exact (l.asymm (Table.lt b)).elim
    exact (l.ne e.symm).elim⟩

theorem adjacent_peak (k : col A (i+1) = clip A i h h) (u : A h i (i+1)) :
    A.Peak (i+1) h i := by
  refine ⟨u,fun {g t} b => ⟨?_,fun _ => Nat.le_of_lt_succ (Table.lt b)⟩⟩
  change col A _ _ _ at b;rw [k] at b
  exact b.elim And.right (fun z => z.2.2)

theorem lower_copy (p : A.Peak (i+1) G i) : col p.down (i+1) = col p.down i := by
  apply column_eq
  intro g t
  change p.down g t (i+1) ↔ p.down g t i
  rw [p.down_same (Nat.lt_succ_self _)]
  rcases lt_or_ge t i with l|l
  · exact p.left_iff l
  exact ⟨fun b => (((p.right_iff l).mp b).2.not_ge (minG b)).elim,fun b => (l.not_gt (Table.lt b)).elim⟩

theorem same_slot (a : R5Z.Letter.Slot A i j r) (b : R5Z.Letter.Slot A i d r) : A h i j ↔ A h i d := by
  cases r with
  | none => exact ⟨fun g => (a _ g).elim,fun g => (b _ g).elim⟩
  | some => exact ⟨fun g => Table.lower b.1 (loc g) (a.2 _ g),fun g => Table.lower a.1 (loc g) (b.2 _ g)⟩

theorem repeat_cells (a : Cells A B 0 3) (f : col A 3 = col A 2) : col B 4 = col B 3 := by
  have m (i : ℕ) : ∃ r, R5Z.Letter.Slot A i 3 r ∧ R5Z.Letter.Slot A i 2 r := by
    obtain ⟨r,k⟩ := slot_exists A i 3
    refine ⟨r,k,?_⟩
    have g (h : Addr) : A h i 2 ↔ A h i 3 := by change col A 2 h i ↔ col A 3 h i;rw [f]
    cases r with
    | none => exact fun h p => k _ ((g h).mp p)
    | some => exact ⟨(g _).mpr k.1,fun h p => k.2 _ ((g h).mp p)⟩
  apply column_eq
  intro h t
  cases t with
  | zero =>
    obtain ⟨_,k,l⟩ := m 0
    exact same_slot (a.middle (by decide) le_rfl k) (a.middle (by decide) (by decide) l)
  | succ i =>
    rcases lt_or_ge i 2 with v|v
    · obtain ⟨_,k,l⟩ := m i
      exact same_slot (a.late (by decide) le_rfl (Nat.zero_le _) (by omega) k)
        (a.late (by decide) (by decide) (Nat.zero_le _) v l)
    refine ⟨fun b => ?_,fun b => (by have := Table.lt b;omega)⟩
    have r : R5Z.Letter.Slot A i 3 none := by
      intro g q;change col A 3 g i at q;rw [f] at q;exact v.not_gt (Table.lt q)
    have q := a.late (by decide) le_rfl (Nat.zero_le _) (by have := Table.lt b;omega) r
    exact (q _ b).elim
end R5ZChain.RankBridge
