import R5ZLetterRow

/-! 分列程序的逐格表。第 0 列分支加 min(L,c[0])，第 1 列分支加 L 与 B 或 L。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {A B C : Table} {j i a x : ℕ} {h k : Addr} {r : Option Addr}

def inserted (a : ℕ) (r : Option Addr) : Option Addr :=
  if a = 0 then r.map (fun h => min G h)
  else if ∃ h, r = some h ∧ second ≤ h then some second else some G

structure Cells (A B : Table) (a x : ℕ) : Prop where
  early : ∀ ⦃j i⦄, a < j → j ≤ x → i < a → Slot B i (j+1) (some G)
  middle : ∀ ⦃j r⦄, a < j → j ≤ x → Slot A a j r → Slot B a (j+1) (inserted a r)
  late : ∀ ⦃j i r⦄, a < j → j ≤ x → a ≤ i → i < j → Slot A i j r →
    Slot B (i+1) (j+1) (r.map (Addr.map (push a 1)))

theorem Cells.same (p : Cells A B a x) (q : Cells A C a x) (e : Same B C (a+1+1))
    (l : a < x) : Same B C (x+1+1) := by
  suffices ∀ j, a < j → j ≤ x+1 → Same B C (j+1) from this _ (by omega) le_rfl
  intro j h
  induction j,h using Nat.le_induction with
  | base => exact fun _ => e
  | succ j y ih =>
    intro t
    have f := ih (by omega)
    have u : j ≤ x := by omega
    apply f.column
    intro h i b
    rcases lt_trichotomy i a with k|rfl|k
    · exact slot_cmp (p.early y u k) (q.early y u k) f b
    · obtain ⟨_,g⟩ := slot_exists A i j
      exact slot_cmp (p.middle y u g) (q.middle y u g) f b
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨_,g⟩ := slot_exists A n j
    exact slot_cmp (p.late y u (by omega) (by omega) g) (q.late y u (by omega) (by omega) g) f b

theorem root_cells (u : A.Slide B 0 1 (x+1)) (z : Slot B 0 1 (some G)) : Cells A B 0 x := by
  refine ⟨fun ⦃_ _⦄ _ _ y => (Nat.not_lt_zero _ y).elim,?_,fun ⦃_ _ _⦄ _ b k l => slot_map u (Nat.lt_succ_of_le b) k l⟩
  intro j r t b h
  have m := slot_gap u (Nat.lt_succ_of_le b) t h z (fun _ v l => (l.not_ge (minG (u.carry (Nat.lt_succ_of_le b) v))).elim)
  have k : inserted 0 r = r.map (fun h => min G (h.map (push 0 1))) := by
    cases r with
    | none => rfl
    | some y =>
      simp only [inserted,if_true,Option.map_some,min_eq_left (minG h.1),min_eq_left (minG (u.carry (Nat.lt_succ_of_le b) h.1))]
  rw [k];exact m

theorem cap_cells (u : A.Slide B 1 1 (x+1)) (z : Slot B 1 2 (some second))
    (v : B G 0 1) (c : Cross A 1 1) (p : ∀ j, 1 < j → j ≤ x → A G 1 j) : Cells A B 1 x := by
  refine ⟨?_,?_,fun ⦃_ _ _⦄ _ b k l => slot_map u (Nat.lt_succ_of_le b) k l⟩
  · intro j i y t l
    obtain rfl : i = 0 := by omega
    have m := u.late (h:=G) (Nat.lt_succ_of_le t) y.le Nat.one_pos
    refine ⟨m.mpr (root (p j y t)),fun g b => (c Nat.one_pos y.le (j:=j) ?_).1.le⟩
    exact (u.late (Nat.lt_succ_of_le t) y.le Nat.one_pos).mp b
  intro j r t b h
  have y := Nat.lt_succ_of_le b
  have m := slot_gap u y t h z (by
    intro h a e
    rcases low_or_own c a with ⟨i,rfl⟩|rfl
    · exact (e.not_ge (((bare_mono 1).monotone (Nat.zero_le i)).trans (Failure.raised _ _ _))).elim
    exact Loc.of_bit v)
  cases r with
  | none => exact (h _ (p j t b)).elim
  | some h' =>
    rcases low_or_own c h.1 with ⟨i,rfl⟩|rfl
    · have d : second ≤ bare 1 i := (bare_mono _).monotone (Nat.zero_le _)
      simpa only [inserted,show ¬1=0 by decide,if_false,Option.map_some,
        min_eq_left (d.trans (Failure.raised _ _ _)),if_pos (show ∃ h, some (bare 1 i) = some h ∧ second ≤ h from ⟨_,rfl,d⟩)] using m
    have d : ¬∃ h, some G = some h ∧ second ≤ h := by
      rintro ⟨_,f,d⟩;cases f;exact gap.not_ge d
    rw [inserted,if_neg (by decide : ¬1=0),if_neg d]
    change Slot B 1 (j+1) (some (min second G)) at m
    rwa [min_eq_right gap.le] at m
end R5Z.Letter
