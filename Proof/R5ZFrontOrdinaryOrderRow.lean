import R5ZFrontOrdinaryOrderFees

/-! 不另设同父首价条件。实写弹栈后的列长排除不应留下的裸槽。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontOrdinaryOrder
open BTBMS R5Z.Phys R5Z.PhysBT
open R5ZStableInflate (Charges)
open R5ZTipOrder (Same First ordinary charges)
open R5ZFullTowerPacket (unpack StackRun)
open R5ZStableCrownBT (Pad Prune)
open R5ZSelfPacketBT (seed)
variable {path : List ℕ} {p q u z : ℕ} {c d a b : Column} {H : Forest} {r t : Charges}

theorem shorter (h : Prune p H a b) : b.length ≤ a.length := by
  induction h with
  | stop => exact le_rfl
  | pop _ _ ih => simp;omega

theorem count (h : StackRun a b c) : c.length ≤ a.length + b.length := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih =>
    have := shorter h
    simp only [List.length_append,List.length_cons,List.length_nil] at *;omega

theorem lost (h : StackRun ((u,Tree.empty)::[(p,Tree.empty)]) ((p,H)::a) c)
    (pos : H ≠ Tree.empty) : c.length ≤ a.length + 2 ∧ (u = p → c.length ≤ a.length + 1) := by
  cases h with
  | @cons _ b _ _ _ pr rest =>
    have small := Forest.empty_lt pos
    have init : Prune p H (seed u p) (if u = p then [] else [(u,Tree.empty)]) := by
      apply Prune.pop (a:=[(u,Tree.empty)]) (e:=(p,Tree.empty)) ⟨rfl,small⟩
      split
      · next e => exact .pop (a:=[]) ⟨e,small⟩ (.stop (by simp))
      next e => exact .stop (by intro v k;cases k;exact fun h => e h.1)
    have eq := pr.unique init
    have l := count rest
    rw [eq,List.length_append] at l
    split at l <;> simp only [List.length_cons,List.length_nil] at l <;> constructor <;> intros <;> omega

inductive Slot (p : ℕ) : Column → Column → Prop where
  | real {h : Forest} {l} (pos : h ≠ Tree.empty) : Slot p ((p,h)::l) ((p,h)::l)
  | bare {i : ℕ} {h : Forest} {l} (low : i < p ∨ i = p ∧ h = Tree.empty) :
      Slot p ((i,h)::l) ((p,Tree.empty)::(i,h)::l)

theorem below_positive {i : ℕ} {h : Forest} (l : i < p ∨ i = p ∧ h = Tree.empty)
    (g : H ≠ Tree.empty) : toLex (i,h) < toLex (p,H) := by
  rw [Prod.Lex.lt_iff];rcases l with v|⟨rfl,rfl⟩
  · exact .inl v
  exact .inr ⟨rfl,Forest.empty_lt g⟩

theorem slot_less (x : Slot p a c) (y : Slot q b d) (h : p < q) : tokens c < tokens d := by
  cases x <;> cases y <;> exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl h))

theorem slot_lt (x : Slot p a c) (y : Slot q b d) :
    tokens c < tokens d ↔ First (· < ·) (· < ·) p q (tokens a) (tokens b) := by
  rcases lt_trichotomy p q with h|rfl|h
  · exact iff_of_true (slot_less x y h) (.inl h)
  · simp only [First,lt_self_iff_false,true_and,false_or]
    cases x with
    | real pos =>
      cases y with
      | real => rfl
      | bare l =>
        exact iff_of_false (LT.lt.not_gt (List.Lex.rel (below_positive (.inr ⟨rfl,rfl⟩) pos)))
          (LT.lt.not_gt (List.Lex.rel (below_positive l pos)))
    | bare l =>
      cases y with
      | real pos =>
        exact iff_of_true (List.Lex.rel (below_positive (.inr ⟨rfl,rfl⟩) pos))
          (List.Lex.rel (below_positive l pos))
      | bare => simp [List.cons_lt_cons_iff]
  exact iff_of_false (slot_less y x h).not_gt (by simp [First,h.not_gt,h.ne'])

theorem last_bound (s : path.Pairwise (· < ·)) (m : p ∈ path)
    (h : q ∈ path.take (path.idxOf p+1)) : q ≤ p := by
  have v := List.idxOf_lt_length_iff.mpr h
  have t := List.getElem?_idxOf h
  rw [List.getElem?_take,if_pos (v.trans_le (List.length_take_le _ _))] at t
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp t
  apply le_of_not_gt
  intro k
  have v' := v.trans_le (List.length_take_le _ _)
  have j := List.pairwise_iff_getElem.mp s _ _ l (List.idxOf_lt_length_iff.mpr m)
  rw [e,List.getElem_idxOf] at j
  rcases Nat.lt_succ_iff.mp v' |>.eq_or_lt with a|a
  · rw [a,List.getElem?_idxOf m] at t;exact k.ne (Option.some.inj t)
  exact k.not_gt (j a)

theorem slots (s : path.Pairwise (· < ·)) (m : p ∈ path) (h : p ≤ u)
    (d : Pad u c p a) (e : StackRun (seed u p) a c)
    (f : a.mapM (unpack z (path.take (path.idxOf p+1))) = some r) :
    ∃ v, Slot u v c ∧ Slot p a v := by
  cases d with
  | zero n => exact ⟨_,.real n,.real n⟩
  | one n =>
    have l := (lost e n).2
    have k : p < u := lt_of_le_of_ne h (by intro g;have := l g.symm;simp at this)
    exact ⟨_,.bare (.inl k),.real n⟩
  | @two p a n =>
    cases a with
    | nil => contradiction
    | cons x a =>
      obtain ⟨q,H⟩ := x
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at f
      obtain ⟨_,v,_⟩ := f
      have k : q ≤ p := last_bound s m (unpacked v).1
      refine ⟨_,.bare (h.lt_or_eq.imp_right (fun eq => ⟨eq,rfl⟩)),.bare ?_⟩
      rcases k.eq_or_lt with rfl|l
      · refine .inr ⟨rfl,?_⟩
        by_contra g
        have := (lost e g).1
        simp at this
      exact .inl l

theorem slot_eq (x : Slot p a c) (y : Slot q b d) :
    tokens c = tokens d ↔ p = q ∧ tokens a = tokens b := by
  rw [le_antisymm_iff,←not_lt,←not_lt,slot_lt x y,slot_lt y x]
  rcases lt_trichotomy p q with h|rfl|h
  · simp [First,h,h.ne]
  · simp [First,le_antisymm_iff,not_lt]
  simp [First,h,h.ne']

theorem row (s : path.Pairwise (· < ·)) (m : p ∈ path) (n : q ∈ path)
    (h : ∀ x ∈ path, x ≤ u)
    (x : Pad u c p a) (e : StackRun (seed u p) a c)
    (f : a.mapM (unpack z (path.take (path.idxOf p+1))) = some r)
    (y : Pad u d q b) (g : StackRun (seed u q) b d)
    (k : b.mapM (unpack z (path.take (path.idxOf q+1))) = some t) :
    (tokens c < tokens d ↔ First (· < ·) (charges ordinary) (path.idxOf p) (path.idxOf q) r t) ∧
    (tokens c = tokens d ↔ path.idxOf p = path.idxOf q ∧ r = t) := by
  obtain ⟨_,v,l⟩ := slots s m (h _ m) x e f
  obtain ⟨_,w,j⟩ := slots s n (h _ n) y g k
  have keys := positions s m n
  simp only [slot_lt v w,slot_eq v w,First,slot_lt l j,slot_eq l j]
  by_cases same : p = q
  · subst q
    have cost := fees s.take f k
    simp only [lt_self_iff_false,false_or,true_and,cost.1,cost.2,and_self]
  simp only [lt_self_iff_false,false_or,true_and,←keys.1,←keys.2,same,false_and,and_self]
end R5ZFrontOrdinaryOrder
