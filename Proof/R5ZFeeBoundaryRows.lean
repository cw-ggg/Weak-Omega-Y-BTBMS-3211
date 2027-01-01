import R5ZFeeBoundaryJoin
/-! 两张原价表只需在公用未满且实际可用的父上相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r L : ℕ} {h g H : Addr}

abbrev Rates := ℕ → Packet Word Word Word

def Reach (A : Table) (q m : ℕ) := q ≤ m ∨ A secondRow m q

structure Safe (A : Table) (q : ℕ) (K J : Rates) : Prop where
  below : ∀ ⦃x⦄, q < x → x < A.n → A.BelowCol q x
  quote : ∀ ⦃f m h⦄, Issuer A f m h → after A f < limit f m h → publicAt A m →
    Reach A q m → K f = J f

variable {K J : Rates}
local notation "S" => priceSheet A K
local notation "T" => priceSheet A J
variable (s : Anchors A) (o : A.Ordered) (e : Safe A q K J)
include s o e

theorem issue (l : 2 ≤ h.q → publicAt A h.q ∧ Reach A q h.q) (f : ℕ) (b : Direct A h.q f) :
    (S).issue A f h = (T).issue A f h := by
  rw [Sheet.issue,Sheet.issue]
  cases t : main A f h with
  | none => rfl
  | some g =>
    have a := (main_some.mp t).1
    obtain ⟨p,z⟩ := l (s.positive o a.1.1 a.2.1).2
    by_cases u : Continued A f g
    · dsimp only;rw [if_pos (Or.inl u : Continued A f g ∨ (S).plus f),if_pos (Or.inl u : Continued A f g ∨ (T).plus f)];rfl
    have y := terminal_issuer b t u
    simp only [priceSheet,sheet]
    rw [from_price y,from_price y]
    by_cases v : after A f < limit f h.q g
    · rw [e.quote y v p z];rfl
    rw [if_neg v,if_neg v];rfl

theorem rows_eq (l : q < x) (z : A publicRow 2 x ∨ h ≤ secondRow) (a : A h i x) :
    (S).old A x h = (T).old A x h ∧ (S).settleLow A x h = (T).settleLow A x h := by
  have use : 2 ≤ h.q → publicAt A h.q ∧ Reach A q h.q := by
    intro t
    have b : secondRow < h := lt_of_not_ge fun v => by
      rcases s.low o a v with rfl|rfl <;> exact (by decide : ¬ 2 ≤ _) t
    have w := s.supplied o (z.resolve_right b.not_ge) (Table.root a) b
    refine ⟨public_in_path w.2,or_iff_not_imp_left.mpr fun n => ?_⟩
    obtain ⟨g,v⟩ := e.below l (Table.bound a)
    have y : A ground 0 x := Table.trans s.first.bit (Table.trans s.second.bit
      (z.resolve_right b.not_ge) public_lt.le) first_lt.le
    have d := Table.lower v ((Table.localize (g:=ground) v (Nat.zero_le q)
      (ground_le (Table.valid v))).mpr y) (ground_le (Table.valid v))
    exact s.ground_chain o w.1 d (lt_of_not_ge n)
  rw [Sheet.old,Sheet.old,Sheet.settleLow,Sheet.settleLow]
  cases w : cover A h.q x with
  | none => exact ⟨rfl,rfl⟩
  | some f =>
    have b := issue s o e use f (cover_some.mp w).1
    refine ⟨b,?_⟩
    dsimp only
    rw [b]
    by_cases j : Direct A h.q (x+1)
    · rw [issue s o e use _ j]
    rw [if_neg j,if_neg j]
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
