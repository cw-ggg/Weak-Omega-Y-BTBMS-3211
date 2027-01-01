import R5ZChargeOrd
/-! (3.3) 的序数解释与字母字典序。低尾必须严格位于所有高叶之下。 -/
set_option autoImplicit false
namespace R5Z.Charge.Table
open Ordinal
open scoped Ordinal
variable {α : Type} (T : Table α)

structure Sorted : Prop where
  mono : StrictMono T.leaf
  low : ∀ l, T.old l < T.leaf 0

inductive Lex : Layer α → Layer α → Prop where
  | low {a b} : T.old a < T.old b → Lex (.low a) (.low b)
  | enter {a h u v} : Lex (.low a) (.tree h u v)
  | head {h k u v t w} : h < k → Lex (.tree h u v) (.tree k t w)
  | kids {h u v t w} : Lex u t → Lex (.tree h u v) (.tree h t w)
  | rest {h u v w} : Lex v w → Lex (.tree h u v) (.tree h u w)

/-- 非增的普通幂和对一组后续指数所要求的上界。 -/
inductive Under (a : Ordinal.{0}) : Layer α → Prop where
  | low (l) : Under a (.low l)
  | tree {h u v} : T.leaf h + T.val u ≤ a → Under a v → Under a (.tree h u v)

inductive Legal : Layer α → Prop where
  | low (l) : Legal (.low l)
  | tree {h u v} : Legal u → Legal v → (∀ i ∈ trace u, i ≤ h) →
      T.Under (T.leaf h + T.val u) v → Legal (.tree h u v)

variable {T} (s : T.Sorted)
include s

theorem lower (h : ℕ) (u : Layer α) : T.leaf 0 ≤ ω ^ (T.leaf h + T.val u) :=
  (T.fixed 0).symm.trans_le (opow_le_opow_right omega0_pos
    ((s.mono.monotone (Nat.zero_le h)).trans le_self_add))

theorem bound {h : ℕ} {u : Layer α} (cap : ∀ i ∈ trace u, i < h) : T.val u < T.leaf h := by
  induction u with
  | low l => exact (s.low l).trans_le (s.mono.monotone (Nat.zero_le _))
  | tree j t v it iv =>
    change ∀ i ∈ j :: (trace t ++ trace v), i < h at cap
    have r := it (fun i m => cap i (by simp [m]))
    have b := iv (fun i m => cap i (by simp [m]))
    have p : IsPrincipal (· + ·) (T.leaf h) := (T.fixed h) ▸ isPrincipal_add_omega0_opow _
    have q := p (s.mono (cap j (by simp))) r
    rw [val_tree]
    exact p (((isNormal_opow one_lt_omega0).strictMono q).trans_eq (T.fixed h)) b

theorem suffix_lt {a b : Ordinal.{0}} {v : Layer α} (q : T.Under a v) (d : a < b)
    (e : T.leaf 0 ≤ ω ^ b) : T.val v < ω ^ b := by
  induction q with
  | low l => exact (s.low l).trans_le e
  | tree p _ ih =>
    rw [val_tree]
    exact isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono (p.trans_lt d)) ih

theorem before {h j : ℕ} {u v t w : Layer α} (q : T.Legal (.tree h u v))
    (d : T.leaf h + T.val u < T.leaf j + T.val t) :
    T.val (.tree h u v) < T.val (.tree j t w) := by
  cases q with
  | tree _ _ _ under =>
    rw [val_tree,val_tree]
    exact (isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono d)
      (suffix_lt s under d (lower s _ _))).trans_le le_self_add

theorem strict {u v : Layer α} (l : T.Legal u) (r : T.Legal v) (p : T.Lex u v) :
    T.val u < T.val v := by
  induction p with
  | low e => exact e
  | enter => rw [val_tree]; exact ((s.low _).trans_le (lower s _ _)).trans_le le_self_add
  | @head h k t v a w e =>
    apply before s l
    cases l with
    | tree _ _ b _ =>
      have f := bound (T:=T) (h:=k) (u:=t) s (fun i m => (b i m).trans_lt e)
      have p : IsPrincipal (· + ·) (T.leaf k) := (T.fixed k) ▸ isPrincipal_add_omega0_opow _
      exact (p (s.mono e) f).trans_le le_self_add
  | kids _ ih =>
    apply before s l
    cases l with
    | tree lt _ _ _ => cases r with
      | tree rt _ _ _ => exact add_lt_add_right (ih lt rt) _
  | rest _ ih =>
    cases l with
    | tree _ lv _ _ => cases r with
      | tree _ rv _ _ => rw [val_tree,val_tree];exact add_lt_add_right (ih lv rv) _

omit s in
theorem total (uniq : Function.Injective T.old) (u v : Layer α) :
    T.Lex u v ∨ u = v ∨ T.Lex v u := by
  induction u generalizing v with
  | low a =>
    cases v with
    | low b =>
      rcases lt_trichotomy (T.old a) (T.old b) with p|p|p
      · exact .inl (.low p)
      · exact .inr (.inl (congrArg _ (uniq p)))
      exact .inr (.inr (.low p))
    | tree => exact .inl .enter
  | tree h u w iu iw =>
    cases v with
    | low => exact .inr (.inr .enter)
    | tree i t v =>
      rcases lt_trichotomy h i with e|rfl|e
      · exact .inl (.head e)
      · rcases iu t with p|rfl|p
        · exact .inl (.kids p)
        · rcases iw v with q|rfl|q
          · exact .inl (.rest q)
          · exact .inr (.inl rfl)
          exact .inr (.inr (.rest q))
        exact .inr (.inr (.kids p))
      exact .inr (.inr (.head e))

theorem order {u v : Layer α} (uniq : Function.Injective T.old) (l : T.Legal u) (r : T.Legal v)
    {m n : ℕ} (a : sizeOf u ≤ m) (b : sizeOf v ≤ n) :
    T.eval (encode m u) < T.eval (encode n v) ↔ T.Lex u v := by
  rw [T.eval_encode a,T.eval_encode b]
  refine ⟨fun z => ?_,strict s l r⟩
  rcases total uniq u v with p|rfl|p
  · exact p
  · exact (lt_irrefl _ z).elim
  exact (z.not_ge (strict s r l p).le).elim

end R5Z.Charge.Table
