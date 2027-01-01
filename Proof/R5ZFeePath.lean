import R5ZFeeOrdinary
/-! 最大返回上的每个实付路径都能在原生更高边插回被扣掉的父，不限制跳步次数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure
noncomputable section
variable {α : Type} [LinearOrder α] {G : Replies α} {A : Table} {b : Addr}
    {x q v m i u w : ℕ} {D : List (Token α)}

def Between (A : Table) (q x : ℕ) (b : Addr) (v : ℕ) :=
  q < v ∧ v < x ∧ SameLow (col A x) (col A v) b v

def Interior (A : Table) (q x : ℕ) (b : Addr) (G : Replies α) :=
  ∀ ⦃v i⦄, Between A q x b v → G.step v i → ∃ m, Next (col A v) b m ∧
    (i = m ∨ (i < m ∧ G.bound m i (G.rest v)))

theorem inside_step (c : Interior A q x b G) (s : Between A q x b v) (k : G.bound v i D) :
    ∃ m, Next (col A v) b m ∧ (m = i ∨ G.bound m i D) := by
  obtain ⟨u,t,y,e⟩ := k
  rcases Relation.ReflTransGen.cases_head t with eq|⟨w,z,g⟩
  · subst u
    obtain ⟨m,n,h|⟨_,a,f,r,l⟩⟩ := c s y
    · exact ⟨_,n,.inl h.symm⟩
    exact ⟨_,n,.inr ⟨a,f,r,e.trans l⟩⟩
  obtain ⟨m,n,h|⟨_,a,f,r,_⟩⟩ := c s z
  · subst w;exact ⟨_,n,.inr ⟨_,g,y,e⟩⟩
  exact ⟨_,n,.inr ⟨_,(f.tail r).trans g,y,e⟩⟩

theorem no_jump (o : A.Ordered) (r : LastReturn A q x) (l : q < v) (t : v < x)
    (e : SameLow (col A x) (col A v) b v) (s : Next (col A v) b m) : q ≤ m := by
  obtain ⟨j,g,a,y,z,n⟩ := r.diff o l t
  have w : b < g := lt_of_not_ge (fun f => n ((e y f).mpr z))
  exact a.trans (s.2 w z)

theorem inside_restore (o : A.Ordered) (r : LastReturn A q x) (c : Interior A q x b G)
    (l : q ≤ v) (t : v < x) (e : SameLow (col A x) (col A v) b v)
    (y : i < q) (k : G.bound v i D) : G.bound q i D := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases l.eq_or_lt with h|h
    · exact h.symm ▸ k
    obtain ⟨m,s,g⟩ := inside_step c ⟨h,t,e⟩ k
    have a := no_jump o r h t e s
    have z := next_lt s
    refine ih m z a (z.trans t) ?_ (g.resolve_left (y.trans_le a).ne')
    obtain ⟨_,w,f⟩ := s.1
    exact fun ⦃_ _⦄ u p => (e (u.trans z) p).trans (Table.branch f u (p.trans w.le))

theorem restore_from (o : A.Ordered) (r : LastReturn A q x) (c : Coupled A b G)
    (l : q ≤ v) (s : A b v x) (y : i < q) (k : G.bound v i D) : G.bound q i D :=
  inside_restore o r (fun ⦃_ _⦄ _ s => c s) l (Table.lt s) (fun ⦃_ _⦄ u p => Table.branch s u p) y k

variable {β : Type} [LinearOrder β] [OrderBot β] {R : Receipts β}
open Failure.FeeStar

def FromLast (R : Receipts β) (A : Table) (q x : ℕ) :=
  tailAt R A q x = [] ∨ ∃ active b i v V t,
    let G := query (total R A) active (face R A q x)
    later q (total R A x) = V ++ [tag v t] ∧ A b v x ∧ Coupled A b G ∧
      Starts i (tailAt R A q x) ∧ G.bound v i (tailAt R A q x)

theorem FromLast.routed (c : FromLast R A q x) (o : A.Ordered) (r : LastReturn A q x) :
    Routed R A q x := by
  rcases c with h|⟨a,b,i,v,V,t,z,e,y,k,w⟩
  · exact .inl h
  have l : q ≤ v := by
    have m : tag v t ∈ later q (total R A x) := by rw [z];simp
    exact of_decide_eq_true (List.mem_filter.mp m).2
  have u : i < q := by
    obtain ⟨d,D,f⟩ := k
    have t : tag i d ∈ tailAt R A q x := by rw [f];exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp t).2
  exact .inr ⟨a,b,i,y,k,restore_from o r y l e u w⟩
end
end R5Z.Fee
