import R5ZRelabel
/-! 高叶计价的两套正规条件。成本端用非增的幂指数，字符端用同胞非增。 -/
set_option autoImplicit false
namespace R5Z.Charge.Table
open Ordinal
open scoped Ordinal
variable {α : Type} (T : Table α)

def HeadLE (a : Ordinal.{0}) : Code α → Prop
  | .low _ => True
  | .atom i => T.leaf i ≤ a
  | .plus e _ => T.eval e ≤ a

inductive Normal : Code α → Prop where
  | low (l) : Normal (.low l)
  | atom (h) : Normal (.atom h)
  | plus {e v} : Normal e → Normal v → (∃ i, top e = some i) →
      (∀ i, e = .atom i → v ≠ .low []) → T.HeadLE (T.eval e) v → Normal (.plus e v)

variable {T} {e c v : Code α} {h : ℕ} {a : Ordinal.{0}}

theorem head_put (T : Table α) (a : Ordinal.{0}) (e v : Code α) :
    T.HeadLE a (put e v) ↔ T.eval e ≤ a := by
  cases e with
  | atom => cases v with
    | low l => cases l <;> rfl
    | atom | plus => rfl
  | low | plus => rfl

theorem head_pack (T : Table α) (a : Ordinal.{0}) (h : ℕ) (u r : Layer α) :
    T.HeadLE a (pack (.tree h u r)) ↔ T.leaf h + T.val u ≤ a := by
  rw [pack_tree,head_put,T.eval_charge _ (T.eval_pack u)]

theorem Normal.put (n : T.Normal e) (m : T.Normal v) (p : top e = some h)
    (b : T.HeadLE (T.eval e) v) : T.Normal (Charge.put e v) := by
  by_cases f : ∀ i, e = .atom i → v ≠ .low []
  · have k : Charge.put e v = .plus e v := by
      cases e with
      | low | plus => rfl
      | atom i =>
        cases v with
        | plus | atom => rfl
        | low l => cases l with
          | nil => exact (f i rfl rfl).elim
          | cons => rfl
    rw [k]; exact .plus n m ⟨_,p⟩ f b
  push Not at f
  obtain ⟨i,rfl,rfl⟩ := f
  exact .atom _

theorem eval_zero (T : Table α) : T.eval (.low []) = 0 := T.zero

theorem exp_head {u : Layer α} (s : T.Sorted) (cap : ∀ i ∈ trace u, i ≤ h)
    (abs : dropHead h u = false) (l : T.Legal u) : T.HeadLE (T.leaf h) (pack u) := by
  cases u with
  | low => trivial
  | tree i t w =>
    rw [T.head_pack]
    rcases (cap i (by simp [trace_tree])).eq_or_lt with rfl|g
    · have e : t = .low [] := by
        cases t with
        | low a => cases a with
          | nil => rfl
          | cons => simp [dropHead] at abs
        | tree => simp [dropHead] at abs
      rw [e,show T.val (.low []) = 0 from T.zero,add_zero]
    cases l with
    | tree _ _ a _ =>
      have c := bound (T:=T) (h:=h) (u:=t) s (fun j m => (a j m).trans_lt g)
      have p : IsPrincipal (· + ·) (T.leaf h) := (T.fixed h) ▸ isPrincipal_add_omega0_opow _
      exact (p (s.mono g) c).le

theorem Under.head {u : Layer α} (p : T.Under a u) : T.HeadLE a (pack u) := by
  cases p with
  | low => trivial
  | tree k _ => exact (T.head_pack _ _ _ _).mpr k

theorem Legal.pack (s : T.Sorted) {u : Layer α} (p : T.Legal u) : T.Normal (Charge.pack u) := by
  induction p with
  | low l => exact .low l
  | @tree h t w q _ cap le it iw =>
    rw [pack_tree]
    have n : T.Normal (charge h (Charge.pack t)) := by
      rw [charge,← dropHead_eq]
      split
      · exact it
      next z =>
        exact Normal.put (.atom h) it (h:=h) rfl (exp_head s cap (Bool.eq_false_iff.mpr z) q)
    apply n.put iw (top_charge _ _)
    rw [T.eval_charge _ (T.eval_pack _)]
    exact le.head

theorem eval_positive (T : Table α) (z : c ≠ .low []) : 0 < T.eval c := by
  cases c with
  | low l => exact T.positive _ (fun e => z (congrArg _ e))
  | atom i => exact (opow_pos _ omega0_pos).trans_eq (T.fixed i)
  | plus => exact (opow_pos _ omega0_pos).trans_le le_self_add

theorem Normal.floor (m : T.Normal c) (p : top c = some h) :
    c = .atom h ∨ T.leaf h < T.eval c := by
  induction m with
  | low => contradiction
  | atom j => exact .inl (congrArg Code.atom (Option.some.inj p : j = h))
  | @plus e v _ _ _ ne _ ih _ =>
    right
    change T.leaf h < ω ^ T.eval e + T.eval v
    rcases ih p with rfl|lt
    · change T.leaf h < ω ^ T.leaf h + _
      rw [T.fixed]
      exact lt_add_of_pos_right _ (T.eval_positive (ne _ rfl))
    exact (T.fixed h).symm.trans_lt (((isNormal_opow one_lt_omega0).strictMono lt).trans_le le_self_add)

theorem Normal.reduced (m : T.Normal c) : Reduced c := by
  induction m with
  | low => exact .low _
  | atom => exact .atom _
  | @plus e v _ nv q ne b ie iv =>
    refine .plus ie iv q (fun i r => ⟨ne i r,?_⟩)
    subst e
    rw [absorbs.eq_def]
    split
    · next t u w =>
      apply Bool.eq_false_iff.mpr
      intro a
      cases nv with
      | plus m _ _ _ _ =>
        have lt := (m.floor (h:=i) (eq_of_beq a)).resolve_left (by simp)
        exact lt.not_ge b
    rfl

end R5Z.Charge.Table
