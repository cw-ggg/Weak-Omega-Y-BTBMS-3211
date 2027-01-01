import R5ZChainCost
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

theorem repr_fee (o : A.Ordered) (l : 0 < x) (b : x ≤ A.n) (w : Law A W n) (y : x ≤ n)
    (u : Ready A x U) : ∃ s : Expr, ∃ p : 0 < len s,
    len s = x ∧ code s = A.take x ∧ col (code (snoc s p (fee W U))) x = U := by
  obtain ⟨s,e⟩ := (o.take x).represent
  have z : len s = x := by rw [← code_n,← e,take_n,min_eq_left b]
  have q : A.Same (code s) x := by rw [← e];exact (take_same _ _).symm
  have r : 0 < len s := by omega
  obtain ⟨m,E⟩ := repr_last r (A.put x U u.1) (by rw [z];rfl)
    (by rw [z];exact (put_same _).trans q) (o.put u.1 u.2)
  have f : col (code (snoc s r m)) (len s) = U := by
    rw [← E,z];exact column_eq fun _ _ => put_last _
  have k := last_fee r (w.same (by rw [z];exact q.symm) (by omega)) m
  rw [f] at k
  exact ⟨s,r,z,e.symm,by rw [k,← z];exact f⟩

theorem fee_dom (o : A.Ordered) (l : 0 < x) (b : x ≤ A.n) (w : Law A W n) (y : x ≤ n)
    (u : Ready A x U) (v : Ready A x V) (a : fee W U ≤ fee W V) : Dom U V x := by
  obtain ⟨s,p,z,e,f⟩ := repr_fee o l b w y u
  obtain ⟨t,q,_,d,k⟩ := repr_fee o l b w y v
  have eq := code_injective (e.trans d.symm);subst t
  rw [← f,← k,← z]
  rcases a.eq_or_lt with a|a
  · rw [a];exact Dom.refl _ _
  exact (snoc_strict p a).1

theorem actual_fee {s : Expr} {v : ℕ} (l : 0 < x) (b : x < len s) (e : s.val[x]? = some v)
    (w : Law (code s) W n) (y : x ≤ n) : fee W (col (code s) x) + 1 = v := by
  let t := OmegaY.Expansion.Dynamics.take s (x+1)
  have z : len t = x+1 := by change (s.val.take (x+1)).length = _;rw [List.length_take,min_eq_left b]
  obtain ⟨m,p,k⟩ := snoc_split z l
  rw [k,snoc_len] at z
  have d := Nat.succ.inj z
  have v' : v = m+1 := by
    have u := congrArg (fun a : Expr => a.val[x]?) k
    change (s.val.take (x+1))[x]? = ((OmegaY.Expansion.Dynamics.take t x).val ++ [m+1])[x]? at u
    rw [List.getElem?_take_of_lt (by omega),e,List.getElem?_append_right d.le,
      show (OmegaY.Expansion.Dynamics.take t x).val.length = x from d,Nat.sub_self] at u
    exact Option.some.inj u
  have same : (code t).Same (code s) (x+1) := by rw [show code t = _ from code_take s _];exact take_same _ _
  rw [← same.colEq (Nat.lt_succ_self _),k,v']
  have same2 : (code (OmegaY.Expansion.Dynamics.take t x)).Same (code s) x := by
    rw [code_take];exact (take_same _ _).trans (same.restrict (Nat.le_succ _))
  have a := last_fee p (w.same (by rw [d];exact same2) (by omega)) m
  rw [d] at a;rw [a]

def clip (A : Table) (x : ℕ) (h g : Addr) : Column := fun a i =>
  (A a i x ∧ a ≤ h) ∨ (i = x ∧ Loc A x a ∧ a ≤ g)

theorem clip_old {a : Addr} (l : i < x) : clip A x h g a i ↔ A a i x ∧ a ≤ h := by
  simp [clip,l.ne]

theorem clip_ready (o : A.Ordered) (z : Loc A x g) (v : g ≤ h) : Ready A (x+1) (clip A x h g) := by
  have dom : ∀ i, i < x+1 → Dom (clip A x h g) (col A i) i := by
    intro i l
    have p : Dom (clip A x h g) (col A x) i := fun ⦃_ _⦄ b t f =>
      (f ((clip_old (by omega)).mp t).1).elim
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|k
    · exact p
    exact p.trans (o k)
  have shape : ∀ ⦃a i⦄, clip A x h g a i → Loc A i a ∧ i < x+1 := by
    rintro a i (⟨p,_⟩|⟨rfl,b,_⟩)
    · exact ⟨loc p,Nat.lt_succ_of_lt (Table.lt p)⟩
    exact ⟨b,Nat.lt_succ_self _⟩
  refine ⟨⟨shape,?_,?_,?_,fun ⦃_ _⦄ b => dom _ (shape b).2⟩,dom⟩
  · rintro a i k t (⟨p,b⟩|⟨rfl,_,b⟩) l y
    · rw [clip_old (l.trans (Table.lt p)),and_iff_left (y.trans b),Table.branch p l y]
    rw [clip_old l,and_iff_left (y.trans (b.trans v))]
  · rintro a i k (⟨p,b⟩|⟨rfl,_,b⟩) l y
    · exact .inl ⟨Table.lower p l y,y.trans b⟩
    exact .inr ⟨rfl,l,y.trans b⟩
  refine ((A.finite x).union (local_finite z)).subset ?_
  rintro a ⟨i,⟨p,_⟩|⟨_,k,y⟩⟩
  · exact .inl ⟨i,p⟩
  exact .inr ⟨k,y⟩

theorem Gmin (p : Loc A x h) : G ≤ h := by
  obtain ⟨t,_,z⟩ := p.first
  cases t with
  | zero => exact z
  | succ t => exact (Addr.tip_left _ (Nat.succ_pos t) _ _).le.trans z

theorem clip_at (a : Addr) : clip A x h g a x ↔ Loc A x a ∧ a ≤ g := by
  have t : ¬ A a x x := fun v => lt_irrefl _ (Table.lt v)
  simp [clip,t]
end
end R5ZChain
