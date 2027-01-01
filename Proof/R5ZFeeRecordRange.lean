import R5ZFeeBundleBill
/-! 在一棵底树的第一处出口，严格记录不超过根。反向由原生有序性取得。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {x y i j : ℕ} {g h : Addr}

theorem record_above_root (b : A.BelowCol x y) : records A x < records A y := by
  obtain ⟨h,p⟩ := b
  obtain ⟨a,v,u⟩ := record_above p
  have t : ∀ z ∈ records A x, z < a := fun z w =>
    lt_of_lt_of_le (Prod.Lex.lt_iff.mpr (.inl (Table.lt ((has _).mp w).bit))) u
  exact sorted_lt (sorted _ _) (sorted _ _) (fun w => lt_irrefl _ (t a w)) v
    (fun z w l => (l.asymm (t z w)).elim)

theorem record_before (o : A.Ordered) (l : x < y) (k : ∀ ⦃i h⦄, A h i y → i < x) :
    records A y ≤ records A x := by
  have d := o l
  by_cases r : Dom (col A x) (col A y) x
  · have t : col A y = col A x := by
      apply column_eq
      intro h i
      exact ⟨fun v => (Dom.antisymm d r (k v)).mp v,fun v => (Dom.antisymm d r (Table.lt v)).mpr v⟩
    exact ((sorted A y).eq_of_mem_iff (sorted A x) (by intro a;rw [has,has,t])).le
  obtain ⟨i,h,_,b,a,w⟩ := (Earlier.of_not_ge d r).witness
  obtain ⟨g,t,m⟩ := max_on (s:={z | A z i x}) ((A.finite x).subset fun _ y => ⟨_,y⟩) ⟨h,b⟩
  have hg : h ≤ g := m _ b
  have rr : RecAt (col A x) g i := by
    refine ⟨t,fun ⦃z⦄ v => m z v,?_⟩
    intro j z u v
    by_contra! q
    have e := hg.trans q
    exact a ((Table.branch ((w j u (Table.lt v) z).mpr v) u e).mpr ((Table.branch v u e).mp b))
  have low : ∀ z, A z i y → z < h := fun _ v => lt_of_not_ge fun n => a (Table.lower v (Table.loc b) n)
  apply le_of_lt
  apply sorted_lt (a:=entry i g) (sorted _ _) (sorted _ _)
  · exact fun v => (low _ ((has _).mp v).bit).not_ge hg
  · exact (has _).mpr rr
  intro z p u
  have c := (has _).mp p
  rcases Prod.Lex.lt_iff.mp u with v|⟨v,e⟩
  · have f := w _ v (k c.bit)
    exact (has _).mpr ⟨(f _).mp c.bit,fun ⦃_⦄ y => c.top ((f _).mpr y),
      fun ⦃_ _⦄ q t => c.later q ((w _ (v.trans q) (Table.lt t) _).mpr t)⟩
  change i = (ofLex z).1 at v
  exact ((low _ (v.symm ▸ c.bit : A (ofLex z).2 i y)).not_ge (hg.trans e.le)).elim

theorem first_above (o : A.Ordered) (l : x < y)
    (r : ∀ i, x < i → i ≤ y → records A x < records A i) : A.BelowCol x y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_contra n
    refine (r _ l le_rfl).not_ge (record_before o l ?_)
    intro i g p
    by_contra! z
    rcases z.eq_or_lt with rfl|z
    · exact n ⟨_,p⟩
    have u := Table.lt p
    exact n ((ih i u z (fun j a b => r j a (b.trans u.le))).trans ⟨_,p⟩)

theorem below_record_iff (o : A.Ordered) : A.BelowCol x y ↔ x < y ∧ ∀ i, x < i → i ≤ y → records A x < records A i :=
  ⟨fun v => ⟨v.left,fun _ a b => record_above_root (interval o (.inr v) a b)⟩,fun ⟨a,b⟩ => first_above o a b⟩
end
end R5Z.Fee
