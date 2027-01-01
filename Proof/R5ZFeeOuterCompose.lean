import R5ZFeeOuterReturn
/-! §§11.3, 11.5. 不是独立双裸入口的返回，沿中间同截面根分解。
所有结论保留原表，适用于只核验相对 4 块内部的情况。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A : Table} {q p d e L : ℕ}

theorem map_strict {α : Type} [LinearOrder α] {g : α → α} (m : StrictMono g) :
    StrictMono (List.map g) := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact (lt_irrefl _ h).elim
    | cons => exact List.nil_lt_cons _ _
  | cons x a ih =>
    cases b with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons y b =>
      rw [List.cons_lt_cons_iff] at h
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      exact h.imp (fun r => m r) (fun r => ⟨congrArg g r.1,ih r.2⟩)

theorem compose (a : after A (p+e) < forecast A p e)
    (b : after A (p+e+L) < forecast A (p+e) L) :
    after A (p+e+L) < forecast A p (e+L) := by
  have c := map_strict (map_strict (moved_strict (p+e) L)) a
  have f : moved (p+e) L ∘ moved p e = moved p (e+L) := by
    funext t
    change entry ((push (p+e) L ∘ push p e) (ofLex t).1)
      (((ofLex t).2.map (push p e)).map (push (p+e) L)) = _
    rw [Addr.map_map,shift_pair (Nat.le_add_right _ _) le_rfl];rfl
  unfold forecast at c
  rw [List.map_map,List.map_comp_map,f] at c
  exact b.trans c

/-- 只查实际最后的同截面根。 -/
def Anchors (A : Table) (q : ℕ) :=
  ∀ p d, q ≤ p → p+d < A.n → OY.LastReturn A p (p+d) → after A (p+d) < forecast A p d

theorem Anchors.full (h : Anchors A q) (l : q ≤ p) (t : p+d < A.n) (u : 0 < d)
    (r : A.Return p (p+d)) : after A (p+d) < forecast A p d := by
  induction d using Nat.strongRecOn generalizing p with
  | ind d ih =>
    by_cases y : ∀ i, p < i → i < p+d → ¬ A.Return i (p+d)
    · exact h _ _ l t ⟨by omega,r.symm,fun ⦃i⦄ a b f => y _ a b f.symm⟩
    push Not at y
    obtain ⟨i,a,b,k⟩ := y
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le a.le
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ d by omega)
    have w : A.Return p (p+e) := r.trans (k.symm.restrict (by omega))
    rw [← Nat.add_assoc] at t k ⊢
    exact compose (ih e (by omega) l (by omega) (by omega) w)
      (ih L (by omega) (by omega) t (by omega) k)

theorem local_iff (o : A.Ordered) : Failure.Local A q ↔ Anchors A q := by
  constructor
  · intro h p d l t r
    have w := r.earlier
    exact (anchor o r.eq.symm (by omega) t).mp (fun _ => h l)
  intro h p d j l w
  obtain ⟨r,t⟩ := over_root w
  exact (anchor o r w.width t).mpr (h.full l t w.width r) j w

/-- 已核内部返回时，剩下的原生检验只需审视首锚的最大返回点。 -/
theorem boundary (o : A.Ordered) (inside : Failure.Local A (p+1)) :
    Failure.Local A p ↔ ∀ d, p+d < A.n → OY.LastReturn A p (p+d) →
      after A (p+d) < forecast A p d := by
  rw [local_iff o]
  refine ⟨fun h d => h _ _ le_rfl,?_⟩
  intro h i d l t r
  rcases l.eq_or_lt with rfl|l
  · exact h d t r
  exact (local_iff o).mp inside _ _ l t r

end R5Z.Outer
