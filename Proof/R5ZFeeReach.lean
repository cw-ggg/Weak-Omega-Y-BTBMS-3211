import R5ZFeeWindow
/-! 真实路径界已排除旧首笔恰好付空及继续扣费两种情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure
noncomputable section
variable {α : Type} [LinearOrder α] {P X Y T D : List (Token α)} {R W : List α} {a : α} {m q : ℕ}

theorem suffix_le {β : Type} [LinearOrder β] {U V : List β} (s : U <:+ V) (d : Desc V) : U ≤ V := by
  obtain ⟨X,rfl⟩ := s
  induction X with
  | nil => exact le_rfl
  | cons a X ih => exact (ih d.tail).trans (Bill.tail_strict d).le

theorem credit_suffix {β : Type} [LinearOrder β] (U V : List β) : V <:+ credit U V := by
  cases V with
  | nil => exact List.nil_suffix
  | cons a V =>
    obtain ⟨_,_,e⟩ := kept U a
    rw [e];exact List.suffix_append _ _


theorem suffix_credit {β : Type} [LinearOrder β] {U V : List β} (s : U <:+ V) (d : Desc V) (D : List β) :
    credit U D <:+ credit V D := by
  obtain ⟨X,rfl⟩ := s
  obtain ⟨y,z,_⟩ := List.pairwise_append.mp d
  have e : credit X U = X ++ U := by
    rw [← OY.reduce_fixed (X:=U) z,← reduce_append y,OY.reduce_fixed z,OY.reduce_fixed d]
  rw [← e,credit_assoc y];exact credit_suffix _ _

theorem scan_suffix (P : List (Token α)) (W R : List α) : scan W R P <:+ P := by
  induction P generalizing R with
  | nil => exact ⟨[],rfl⟩
  | cons a P ih =>
    rw [scan]
    split
    · exact (ih _).trans (List.suffix_cons _ _)
    exact ⟨[],rfl⟩

theorem beyond (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1)
    (w : credit (amount P) [a] ≤ W) (T : List (Token α)) :
    scan W [] (credit P (tag m a::T)) <:+ T := by
  obtain ⟨Z,K,e,c,y⟩ := retained d l T a
  have h : Desc (amount Z) := by rw [amount,walk_credit (by simp [Desc]),nil_credit];exact reduce_desc _
  rw [e,amount_append,absorb h y] at w
  rw [c,scan_prefix (P:=Z) (R:=[]) ((credit_pos (amount Z) a).le.trans w)]
  change scan W (amount Z) _ <:+ _
  rw [scan,show cost (tag m a) = a from rfl,if_pos w]
  exact scan_suffix _ _ _

/-- 右方的当前实槽列由截去晚父的余账 D 加结余 Y 构成。仅凭路径上界就不能把原位的第一结余件扣完。 -/
theorem not_spent (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1) (t : Desc (tag m a::X))
    (k : tag m a::X ≤ Y) (r : Desc (credit D Y))
    (b : credit D Y ≤ scan W [] (credit P (tag m a::X))) : W < credit (amount P) [a] := by
  by_contra! w
  have u := suffix_le (credit_suffix D Y) r
  have v := suffix_le (beyond d l w X) t.tail
  exact (Bill.tail_strict t).not_ge (k.trans (u.trans (b.trans v)))

theorem reach (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1) (t : Desc (tag m a::X))
    (k : tag m a::X ≤ Y) (r : Desc (credit D Y)) (s : D <:+ P)
    (u : amount (preceding P D) ≤ W) (b : credit D Y ≤ scan W [] (credit P (tag m a::X))) :
    W < credit (amount P) [a] ∧ tag m a::X = Y ∧ scan W [] (credit P (tag m a::X)) = credit D Y := by
  have z := not_spent d l t k r b
  have v : scan W [] P <:+ D := by
    rw [← preceding_eq s,scan_prefix (P:=preceding P D) (R:=[]) u]
    exact scan_suffix _ _ _
  have dd : Desc D := by
    obtain ⟨U,rfl⟩ := s
    exact (List.pairwise_append.mp d).2.1
  rw [scan_short d l (show Desc ([] : List α) from .nil) z] at b ⊢
  have y := suffix_le (suffix_credit v dd Y) r
  have e := le_antisymm k ((credit_strict _).le_iff_le.mp (y.trans b))
  exact ⟨z,e,le_antisymm ((credit_strict _).monotone k |>.trans y) b⟩
end
end R5Z.Fee
