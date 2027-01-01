import R5ZCantorBudget
/-! Lexicographic comparison in (3.2), with no assumption on noncanonical tails. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid table)
open R5Z.Cantor.Small (score epsilon increase)
open Ordinal hiding zero
open scoped Ordinal
variable {m i j : ℕ} {a b c d : Layer}

theorem within_power {x y : Ordinal.{0}} (v : Valid m a) (h : (table m).Under x a)
    (l : x < y) (r : score m ≤ ω ^ y) : (table m).val a < ω ^ y := by
  induction h with
  | low u =>
    cases v with
    | low p q => exact ((ChargeLabel.low_iff p).mp q).trans_le r
  | tree g _ ih =>
    cases v with
    | tree _ w _ _ =>
      rw [Charge.Table.val_tree]
      exact isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono
        (g.trans_lt l)) (ih w)

theorem high_power (j : ℕ) (b : Layer) : score m ≤ ω ^ (score (m+j) + (table m).val b) :=
  (epsilon m).symm.trans_le (opow_le_opow_right omega0_pos
    ((increase.monotone (Nat.le_add_right m j)).trans le_self_add))

theorem inner_lt (l : i < j) (v : Valid m a) (cap : ∀ k ∈ Charge.trace a, k ≤ i) :
    score (m+i) + (table m).val a < score (m+j) := by
  have e : IsPrincipal (· + ·) (score (m+j)) := (epsilon _) ▸ isPrincipal_add_omega0_opow _
  exact e (increase (Nat.add_lt_add_left l m)) (v.bound fun k u => (cap k u).trans_lt l)

theorem earlier (u : Valid m (.tree i a c))
    (e : score (m+i) + (table m).val a < score (m+j) + (table m).val b) :
    (table m).val (.tree i a c) < (table m).val (.tree j b d) := by
  cases u with
  | tree _ v _ h =>
    rw [Charge.Table.val_tree,Charge.Table.val_tree]
    exact ((isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono e)
      (within_power v h e (high_power _ _)))).trans_le le_self_add

theorem strict (v : Valid m a) (w : Valid m b) (e : (table m).Lex a b) :
    (table m).val a < (table m).val b := by
  induction e with
  | low g => exact g
  | @enter u h t l =>
    cases v with
    | low p q =>
      rw [Charge.Table.val_tree]
      exact (((ChargeLabel.low_iff p).mp q).trans_le (high_power h t)).trans_le le_self_add
  | head l =>
    apply earlier v
    cases v with
    | tree s _ cap _ => exact (inner_lt l s cap).trans_le le_self_add
  | kids _ ih =>
    apply earlier v
    cases v with
    | tree va _ _ _ =>
      cases w with
      | tree vb _ _ _ => exact add_lt_add_right (ih va vb) _
  | rest _ ih =>
    cases v with
    | tree _ va _ _ =>
      cases w with
      | tree _ vb _ _ =>
        rw [Charge.Table.val_tree,Charge.Table.val_tree]
        exact add_lt_add_right (ih va vb) _

variable {H α : Type} [LinearOrder H] [LinearOrder α]

inductive Before : Named H α → Named H α → Prop where
  | low {x y} : x < y → Before (.tail x) (.tail y)
  | enter {x h u v} : Before (.tail x) (.node h u v)
  | head {h j u v t w} : h < j → Before (.node h u v) (.node j t w)
  | kids {h u v t w} : Before u t → Before (.node h u v) (.node h t w)
  | rest {h u v w} : Before v w → Before (.node h u v) (.node h u w)

theorem trichotomy (s t : Named H α) : Before s t ∨ s = t ∨ Before t s := by
  induction s generalizing t with
  | tail x =>
    cases t with
    | tail y =>
      rcases lt_trichotomy x y with h|rfl|h
      · exact .inl (.low h)
      · exact .inr (.inl rfl)
      exact .inr (.inr (.low h))
    | node => exact .inl .enter
  | node h u v l r =>
    cases t with
    | tail => exact .inr (.inr .enter)
    | node j a b =>
      rcases lt_trichotomy h j with e|rfl|e
      · exact .inl (.head e)
      · rcases l a with e|rfl|e
        · exact .inl (.kids e)
        · rcases r b with e|rfl|e
          · exact .inl (.rest e)
          · exact .inr (.inl rfl)
          exact .inr (.inr (.rest e))
        exact .inr (.inr (.kids e))
      exact .inr (.inr (.head e))

end R5Z.Cantor.Named
