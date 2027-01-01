import R5ZOYInsert

/-! §7.1 发出者，§9.3 实际底树范围内的临界列。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
variable {A : Table} {q i j f x : ℕ} {h g : Addr}

def Direct (A : Table) (q f : ℕ) : Prop :=
  A.BelowCol q f ∧ ∀ ⦃i⦄, A.BelowCol i f → i ≤ q

def Inside (A : Table) (f x : ℕ) : Prop := f = x ∨ A.BelowCol f x

theorem interval (o : A.Ordered) (z : Inside A f x) (l : f < i) (u : i ≤ x) :
    A.BelowCol f i := by
  rcases z with rfl|⟨h,b⟩
  · exact (l.not_ge u).elim
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases u.eq_or_lt with rfl|t
    · exact ⟨h,b⟩
    by_cases e : A h f i
    · exact ⟨h,e⟩
    obtain ⟨r,g,v,w,y,_⟩ := o t l b e
    exact (ih r w v (w.trans t).le).trans ⟨g,y⟩

theorem Direct.cover (r : Direct A q f) (z : Inside A f x) (b : A h q x) : A h q f := by
  rcases z with rfl|z
  · exact b
  by_contra w
  obtain ⟨i,g,l,_,y,_⟩ := z.order r.1.left b w
  exact l.not_ge (r.2 ⟨g,y⟩)

theorem Direct.unique (r : Direct A q f) (s : Direct A q i)
    (u : Inside A f x) (v : Inside A i x) : f = i := by
  have one : ∀ {j k}, Direct A q j → Direct A q k → Inside A j x → Inside A k x → ¬ j < k := by
    intro j k a b z t l
    apply a.1.left.not_ge
    apply b.2
    rcases z with rfl|z
    · rcases t with rfl|w
      · exact (lt_irrefl _ l).elim
      exact (l.not_ge w.left.le).elim
    rcases t with rfl|w
    · exact z
    exact z.chain w l
  exact le_antisymm (le_of_not_gt (one s r v u)) (le_of_not_gt (one r s u v))

theorem issuer (b : A h q x) : ∃! f, Direct A q f ∧ Inside A f x ∧ A h q f := by
  have aux : ∀ t, A.BelowCol q t → ∃ f, Direct A q f ∧ Inside A f t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro w
      by_cases z : ∀ ⦃i⦄, A.BelowCol i t → i ≤ q
      · exact ⟨t,⟨w,z⟩,.inl rfl⟩
      push Not at z
      obtain ⟨i,l,e⟩ := z
      obtain ⟨f,r,u⟩ := ih i l.left (w.chain l e)
      refine ⟨f,r,.inr ?_⟩
      rcases u with rfl|u
      · exact l
      exact u.trans l
  obtain ⟨f,r,z⟩ := aux x ⟨h,b⟩
  exact ⟨f,⟨r,z,r.cover z b⟩,fun i y => Direct.unique y.1 r y.2.1 z⟩

/-- 此处只假设在底树内且真正发到拟补档。中间所有根的数值界无需另设。 -/
theorem issued_critical {s : Expr} (w : 0 < len s) (l : len s = x+1)
    (b : code s h q f) (z : Inside (code s) f x) :
    ∃! m, col (code (snoc s w m)) (len s) = single (code s) q h := by
  have y : f ≤ x := z.elim Eq.le (fun t => t.left.le)
  apply critical_exists w (by omega : f < len s) b
  intro i t u
  exact interval (code_order _) z t (by omega)

end R5Z.OY
