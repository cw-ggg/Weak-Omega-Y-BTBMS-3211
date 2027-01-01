import R5ZBill
/-! 按实父逐行写入任意多个同父价，再按带父字归约。
    此模型用于价格已确定的片段。末款转交在归约之前单独处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Z.Failure.Bill
open OY OY.Projection
open OmegaY.Normalization.Scale Table
variable {α : Type} [LinearOrder α] {X Y : List ℕ} {A : Table} {x i q n : ℕ}
  {P Q : List (Slot α)} {a : Slot α} {ok : Addr → Prop}

theorem trace_bound (p : OY.Trace (col A x) x ok X)
    (f : ∀ ⦃g i⦄, ok g → A g i x → i ≤ q) : ∀ i ∈ X, i ≤ q := by
  have l := trace_limit p (q:=q+1) (fun ⦃_ _⦄ t y => Nat.lt_succ_of_le (f t y))
  exact fun i e => Nat.le_of_lt_succ (l i e)

theorem trace_desc (p : OY.Trace (col A x) x ok X) : Desc X := by
  induction p with
  | nil => exact .nil
  | cons a b ih =>
    exact List.pairwise_cons.mpr ⟨trace_bound b (fun ⦃_ _⦄ t y => a.last (Table.lt y) t.1 y),ih⟩

abbrev Rate (α : Type) := ℕ → ℕ → List (Letter α)

/-- 第一参数为当前实列内的行编号，第二参数为真实父。
    用同父归约前的原清单，允许一个付款位置不产生额外实件。 -/
def raw (r : Rate α) (n : ℕ) (X : List ℕ) : List (Slot α) :=
  X.foldr (fun i rest k => (r k i).map (mark i) ++ rest (k+1)) (fun _ => []) n

omit [LinearOrder α] in
theorem raw_cons (r : Rate α) (n i : ℕ) (X : List ℕ) :
    raw r n (i::X) = (r n i).map (mark i) ++ raw r (n+1) X := rfl

omit [LinearOrder α] in
theorem raw_append (r : Rate α) (n : ℕ) (X Y : List ℕ) :
    raw r n (X++Y) = raw r n X ++ raw r (n+X.length) Y := by
  induction X generalizing n with
  | nil => simp [raw]
  | cons i X ih =>
    rw [List.cons_append,raw_cons,ih,raw_cons,List.append_assoc,List.length_cons,
      show n+1+X.length = n+(X.length+1) by omega]

omit [LinearOrder α] in
theorem raw_mem {r : Rate α} (e : a ∈ raw r n X) : (ofLex a).1 ∈ X := by
  induction X generalizing n with
  | nil => contradiction
  | cons i X ih =>
    rw [raw_cons] at e
    rcases List.mem_append.mp e with m|m
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih m)

theorem reduced_mem (e : a ∈ reduce P) : a ∈ P := by
  induction P with
  | nil => exact e
  | cons z P ih =>
    rw [reduce] at e
    rcases credit_mem e with m|m
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp m))
    exact List.mem_cons_of_mem _ (ih m)

theorem retained (e : a ∈ P) : ∃ b T, reduce P = b::T ∧ a ≤ b := by
  induction P with
  | nil => contradiction
  | cons b P ih =>
    rw [reduce]
    rcases List.mem_cons.mp e with rfl|e
    · cases reduce P with
      | nil => exact ⟨_,_,rfl,le_rfl⟩
      | cons c Q =>
        rw [credit]
        split
        · next z => exact ⟨_,_,rfl,z.le⟩
        exact ⟨_,_,rfl,le_rfl⟩
    obtain ⟨c,T,t,k⟩ := ih e
    rw [t,credit]
    split
    · exact ⟨_,_,rfl,k⟩
    next z => exact ⟨_,_,rfl,k.trans (le_of_not_gt z)⟩

theorem raw_start {r : Rate α} (e : r n q ≠ []) (Y : List ℕ) :
    ∃ b T, reduce (raw r n (q::Y)) = b::T ∧ q ≤ (ofLex b).1 := by
  obtain ⟨z,h⟩ := List.exists_mem_of_ne_nil _ e
  have v : mark q z ∈ raw r n (q::Y) := by
    rw [raw_cons];exact List.mem_append_left _ (List.mem_map_of_mem h)
  obtain ⟨b,T,u,l⟩ := retained v
  exact ⟨b,T,u,(Prod.Lex.le_iff.mp l).elim (fun a => a.le) (fun a => a.1.le)⟩

/-- 原连续段可以有付空的行。升到 q 的新行需要实付非空。 -/
theorem larger {r s : Rate α} (l : ∀ i ∈ X, i < q) (e : s n q ≠ []) :
    reduce (raw r n X) < reduce (raw s n (q::Y)) := by
  obtain ⟨b,T,u,k⟩ := raw_start e Y
  rw [u]
  cases z : reduce (raw r n X) with
  | nil => exact List.Lex.nil
  | cons a X' =>
    have t : a ∈ reduce (raw r n X) := by rw [z];exact List.mem_cons_self
    exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl ((l _ (raw_mem (reduced_mem t))).trans_le k)))

theorem raised {r s : Rate α} {L R : List ℕ} (f : raw r 0 L = raw s 0 L)
    (l : ∀ i ∈ R, i < q) (e : s L.length q ≠ []) :
    reduce (raw r 0 (L++R)) < reduce (raw s 0 (L++[q])) := by
  rw [raw_append,raw_append,f,reduce_split,reduce_split,Nat.zero_add]
  exact credit_strict _ (larger l e)

variable [OrderBot α] {K J : α}

theorem larger_cut {r s : Rate α} (l : ∀ i ∈ X, i < q) (e : s n q ≠ []) :
    cutTail K (reduce (raw r n X)) < cutTail J (reduce (raw s n (q::Y))) := by
  apply lt_of_lt_of_le _ (cutTail_ge _ _)
  obtain ⟨b,T,u,k⟩ := raw_start e Y
  rw [u]
  cases z : reduce (raw r n X) with
  | nil => exact List.Lex.nil
  | cons a X' =>
    have t : a ∈ reduce (raw r n X) := by rw [z];exact List.mem_cons_self
    rw [cutTail]
    exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl ((l _ (raw_mem (reduced_mem t))).trans_le k)))

theorem strict_cut {r : Rate α} (v : K ≤ J) (d : Desc X) (h : X < Y)
    (e : ∀ n i, r n i ≠ []) (p : Early K (raw r n X)) :
    cutTail K (reduce (raw r n X)) < cutTail J (reduce (raw r n Y)) := by
  induction X generalizing n Y with
  | nil =>
    cases Y with
    | nil => exact (lt_irrefl _ h).elim
    | cons i Y => exact larger_cut (by simp) (e _ _)
  | cons i X ih =>
    cases Y with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons j Y =>
      rcases List.cons_lt_cons_iff.mp h with t|⟨rfl,t⟩
      · refine larger_cut ?_ (e _ _)
        intro k m
        rcases List.mem_cons.mp m with rfl|m
        · exact t
        exact (d.le m).trans_lt t
      rw [raw_cons] at p
      rw [raw_cons,raw_cons,reduce_split,reduce_split,
        credit_strict_compare (fun _ h => p _ (List.mem_append_left _ (reduced_mem h))) v]
      exact ih d.tail t (fun _ h => p _ (List.mem_append_right _ h))

/-- 当早父实字在 X 首差，而且沿用的旧费表每行给出一笔或多笔，
    在两端不同的名界截止后，带父收费仍严格较高。 -/
theorem at_end {B : Table} {d j r m : ℕ} {H g : Addr}
    (w : Forecast A B q d j) (p : Entry A q d j r m H) (t : r+1 = j)
    (s : SlotMax A (r+1) r g) (l : H.tip r 0 ≤ g) (u : g < H)
    (s' : SlotMax A (r+1+d) (r+d) (g.map (OneY.Normalization.push q d))) :
    ∃ X Y, OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X ∧
      OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y ∧ X < Y ∧
      ∀ (R : Rate α) (K J : α), K ≤ J → (∀ n i, R n i ≠ []) → Early K (raw R 0 X) →
      cutTail K (reduce (raw R 0 X)) < cutTail J (reduce (raw R 0 Y)) := by
  obtain ⟨c,c',f⟩ := w.same_slot p.fromQ p.before p.left.paid p.old p.bound s l u s'
  obtain ⟨X,Y,a,b,h⟩ := w.high_strict p.fromQ p.before s.bit l f c c'
  have z := (h.resolve_left (fun k => k.1.ne t)).2
  exact ⟨X,Y,a,b,z,fun _ _ _ e => strict_cut e (trace_desc a) z⟩

end R5Z.Failure.Bill
