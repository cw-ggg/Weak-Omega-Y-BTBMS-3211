import R5ZStarPay
import R5ZOYCommute
/-! (10.6) 带父右加和两端不同的本名截止。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure.Bill
open OY OY.Projection
variable {α : Type} [LinearOrder α] [OrderBot α]
    {K J : α} {a b : Slot α} {P X Y : List (Slot α)}

/-- 早前件不会因转交易名上取而被意外抹去。 -/
theorem gap (e : ¬ hit K (ofLex b).2) (l : a ≤ b) : bill K a ≤ b := by
  rcases Prod.Lex.le_iff.mp l with v|⟨v,t⟩
  · exact Prod.Lex.le_iff.mpr (.inl v)
  apply Prod.Lex.le_iff.mpr
  refine .inr ⟨v,?_⟩
  change up K (ofLex a).2 ≤ _
  by_cases h : hit K (ofLex a).2
  · exact early_gap e h t
  rwa [up,if_neg h]

theorem commute (e : Early K P) (X : List (Slot α)) :
    cutTail K (credit P X) = credit P (cutTail K X) := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    have v := e b List.mem_cons_self
    have w : Early K P := fun a t => e _ (List.mem_cons_of_mem _ t)
    have z : bill K b = b := by simp [bill,mark,up,v]
    cases X with
    | nil =>
      have h : cutTail K P = P := by simpa [cutTail] using ih w
      simp [cutTail,z,v,h]
    | cons a X =>
      by_cases h : b < a
      · have l := h.trans_le (bill_ge K a)
        simp [credit,cutTail,h,l]
      have l := (gap v (le_of_not_gt h)).not_gt
      rw [credit,if_neg h,cutTail,if_neg v,z,ih w,cutTail,credit,if_neg l]

omit [OrderBot α] in
theorem earlier (e : Early K P) (l : K ≤ J) : Early J P :=
  fun _ z y => e _ z (l.trans y)

theorem credit_compare (e : Early K P) (l : K ≤ J) :
    cutTail K (credit P X) ≤ cutTail J (credit P Y) ↔ cutTail K X ≤ cutTail J Y := by
  rw [commute e,commute (earlier e l),(credit_strict P).le_iff_le]

theorem credit_strict_compare (e : Early K P) (l : K ≤ J) :
    cutTail K (credit P X) < cutTail J (credit P Y) ↔ cutTail K X < cutTail J Y := by
  rw [commute e,commute (earlier e l),(credit_strict P).lt_iff_lt]

theorem pass {U V : α} (e : Early K P) (l : K ≤ J) (k : ⊥ < K)
    (u : K ≤ U) (v : J ≤ V) :
    cutTail K (credit P (cutTail U X)) ≤ cutTail J (credit P (cutTail V Y)) ↔
    cutTail K X ≤ cutTail J Y := by
  rw [credit_compare e l,cutTail_compose k u,cutTail_compose (k.trans_le l) v]

/-- (10.7) 等额分支。真实结余非空且非增，删掉第一笔即严格变小。 -/
theorem tail_strict {β : Type} [LinearOrder β] {b : β} {P : List β} (e : Desc (b::P)) :
    P < b::P := by
  induction P generalizing b with
  | nil => exact List.Lex.nil
  | cons a P ih =>
    rcases (e.le (b:=a) List.mem_cons_self).eq_or_lt with rfl|l
    · exact List.Lex.cons (ih e.tail)
    exact List.Lex.rel l

theorem exact_residual {β γ : Type} [LinearOrder β] [LinearOrder γ] {Q S : γ}
    {a : β} {P X Y D E : List β} (e : Desc (a::X)) (u : a::X ≤ Y) (v : D ≤ E) (atMost : Q ≤ S)
    (full : Q = S → D = Y ∧ E = X)
    (short : Q < S → D = credit P Y ∧ E = credit P (a::X)) :
    Q < S ∧ D = E ∧ a::X = Y := by
  rcases atMost.eq_or_lt with eq|lt
  · obtain ⟨rfl,rfl⟩ := full eq
    exact ((tail_strict e).not_ge (u.trans v)).elim
  obtain ⟨rfl,rfl⟩ := short lt
  exact ⟨lt,le_antisymm v ((credit_strict P).monotone u),
    le_antisymm u ((credit_strict P).le_iff_le.mp v)⟩

end R5Z.Failure.Bill
