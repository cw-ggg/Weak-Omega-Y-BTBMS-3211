import R5ZFeeOuterHat
import R5ZChargeOrder
/-! §11.4. 比较的双方使用同一本普通薄词价表。只需追踪第一次真正抽走低孩子的位置。 -/
set_option autoImplicit false
namespace R5Z.Outer.Y
open Charge
variable {α : Type} {c : State} {v f u : Word}

def packet (m : ℕ) (w : Word) := w.takeWhile (· > m)

/-- 截到第一次退出时的严格号，在接回任意原后文后保持。 -/
theorem packet_lt {m : ℕ} (h : packet m v < packet m f) : v < f := by
  unfold packet at h
  induction v generalizing f with
  | nil =>
    cases f with
    | nil => exact (lt_irrefl _ h).elim
    | cons => exact List.nil_lt_cons _ _
  | cons x v ih =>
    cases f with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons y f =>
      rw [List.takeWhile_cons,List.takeWhile_cons] at h
      rw [List.cons_lt_cons_iff]
      simp only [decide_eq_true_eq] at h
      by_cases e : m < y
      · rw [if_pos e] at h
        split at h
        · rw [List.cons_lt_cons_iff] at h
          exact h.imp_right fun ⟨p,b⟩ => ⟨p,ih b⟩
        left;omega
      rw [if_neg e] at h
      exact (List.not_lt_nil _ h).elim

/-- 只对同一挂点下实际列入表的整片薄词解释普通值。 -/
structure Book (α : Type) where
  T : Table α
  sorted : T.Sorted
  value : ℕ → Word → Option Ordinal.{0}
  mono : ∀ {m x y a b}, value m x = some a → value m y = some b → a < b → x < y

variable {B : Book α}

noncomputable def old (B : Book α) (c : State) : Word → Prop
  | [] => True
  | x :: t => (delta c x = 1 → ∃ l, B.value (x-1) (packet (x-1) (x :: t)) = some (B.T.old l)) ∧
      old B (advance c x) t

/-- 记录首次真正改变数字的低片。把 `m+2` 改为 `m+1` 后，实际新片的价由高叶幂和给出。
后面的其他改写任意，首差以后不需作比较。 -/
inductive Change (B : Book α) : State → Word → Word → Prop where
  | nil (c : State) : Change B c [] []
  | copy {c : State} {x : ℕ} {f u : Word} : Change B (advance c x) f u → Change B c (x::f) (x::u)
  | low {c : State} {m : ℕ} {f u : Word} {h : ℕ} {t w : Layer α} {n : ℕ} : delta c (m+2) = 2 →
      sizeOf (Layer.tree h t w : Layer α) ≤ n →
      B.value m (packet m ((m+1)::u)) = some (B.T.eval (Charge.encode n (.tree h t w))) →
      Change B c ((m+2)::f) ((m+1)::u)

theorem lower_two {m : ℕ} (h : delta c (m+2) = 2) : delta c (m+1) = 1 := by
  unfold delta at h ⊢
  split at h
  · contradiction
  next n =>
    have a := owner_lower c.rev (x:=m+2) (y:=m+1) (by omega) (by omega)
    have e : ¬ hidden c (m+1) := fun y => n ⟨y.1,y.2.trans_le (by omega)⟩
    rw [if_neg e,a];omega

theorem promote_ge (k : Change B c f u) (s : good c v) (o : old B c v) (l : v ≤ f) : v ≤ u := by
  induction k generalizing v with
  | nil => exact l
  | copy _ ih =>
    cases v with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons y v =>
      rw [cons_le] at l ⊢
      rw [good] at s
      rw [old] at o
      rcases l with y|⟨rfl,y⟩
      · exact .inl y
      exact .inr ⟨rfl,ih s.2.2.2 o.2 y⟩
  | @low c m f u h t w n a b p =>
    cases v with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons y v =>
      rw [cons_le] at l
      rw [good] at s
      have z : y ≠ m+2 := fun e => s.2.1 (e.symm ▸ a)
      have d : y < m+2 := l.resolve_right (fun q => z q.1)
      rcases lt_or_eq_of_le (show y ≤ m+1 by omega) with e|e
      · exact cons_le.mpr (.inl e)
      subst y
      rw [old] at o
      obtain ⟨i,r⟩ := o.1 (lower_two a)
      rw [Nat.add_sub_cancel] at r
      rw [B.T.eval_encode b,B.T.val_tree] at p
      exact (packet_lt (B.mono r p (((B.sorted.low i).trans_le
        (Table.lower B.sorted h t)).trans_le le_self_add))).le

/-- 单步只需旧普通片、首个高名片的实际字面实现。后续 7 块的降块结果不受限制。 -/
theorem lift_ge (k : Change B initial f u) (s : Candidate v) (o : old B initial v)
    (l : v ≤ f) (rest : List Word) : ∃ w, first u rest = some w ∧ v ≤ w :=
  first_ge s (promote_ge k s.2 o l) rest

end R5Z.Outer.Y
