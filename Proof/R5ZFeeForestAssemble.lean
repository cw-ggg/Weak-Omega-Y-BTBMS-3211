import R5ZFeeForestReturn
/-! §9.4 由一棵的内头、其末低片和普通尾的局部比较推出整片比较。前缀短的一端可有不同的末款。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k : ℕ} {L R : List ℕ}

/-- `u,v` 给出副列区间，`m` 是开组父，`q,d` 是比较前所作的原生移号。 -/
structure Side where
  m : ℕ
  u : ℕ
  v : ℕ
  q : ℕ
  d : ℕ

variable {a b : Side}

def Side.raw (a : Side) (A : Table) (i j : ℕ) := run A a.q a.d i j

def Side.index (a : Side) (i : ℕ) := i + a.d

def Side.name (a : Side) (A : Table) (i : ℕ) := absName A a.m a.v i

structure AtRoot (A : Table) (a : Side) (i j : ℕ) : Prop where
  direct : Direct A a.u i
  whole : RootRange A (records A i) i j
  last : j ≤ a.v

structure Aligned (A : Table) (a b : Side) : Prop where
  left : Marked A a.m a.u a.v
  right : Marked A b.m b.u b.v
  positive : 2 ≤ a.q
  positive' : 2 ≤ b.q
  old : b.d = 0 ∨ b.m ≤ b.q
  same : push a.q a.d a.u = push b.q b.d b.u

variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν]
    {P : Parts γ β ν}

def inside (P : Parts γ β ν) (i : ℕ) := toLex (P.core i,P.low i)

/-- 严格首差必须严格同向。同字时允许末款下降。 -/
def Keeps {α : Type} [LinearOrder α] (U V : Word) (x y : α) := x < y ∨ x = y ∧ U = V

/-- 仅在两边名次、D/S 都相同且各自只取一棵时使用。 -/
def Single (A : Table) (P : Parts γ β ν) (a b : Side) :=
  ∀ ⦃i j x y k⦄, AtRoot A a i j → AtRoot A b x y → a.index i = b.index x →
    (a.q ≤ i ∨ a.d = 0) → (b.q ≤ x ∨ b.d = 0) → a.name A i = some k → b.name A x = some k → a.raw A i j ≤ b.raw A x y →
    (a.raw A i j = b.raw A x y → j < a.v → y < b.v) →
    Keeps (a.raw A i j) (b.raw A x y) (inside P i) (inside P x)

structure Tails (A : Table) (P : Parts γ β ν) (a b : Side) : Prop where
  nonzero : ∀ ⦃x⦄, Direct A b.u x → x < b.v → b.name A x = none → ⊥ < P.ordinary b.u x b.v
  weak : ∀ ⦃i x⦄, Direct A a.u i → i < a.v → Direct A b.u x → x < b.v → a.index i = b.index x →
    a.name A i = none → b.name A x = none → a.raw A i a.v ≤ b.raw A x b.v →
    Keeps (a.raw A i a.v) (b.raw A x b.v) (P.ordinary a.u i a.v) (P.ordinary b.u x b.v)

omit [LinearOrder ν] [OrderBot ν] in
theorem single_lt (P : Parts γ β ν) (h : inside P i < inside P j) (k : ℕ) :
    twig P i k < twig P j k := by
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp h with a|⟨e,b⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,a⟩))
  exact .inr ⟨congrArg (fun x => toLex (k,x)) e,b⟩

omit [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν] in
theorem single_eq (P : Parts γ β ν) (e : inside P i = inside P j) (k : ℕ) :
    twig P i k = twig P j k := by
  obtain ⟨e,f⟩ := Prod.mk.inj (toLex.injective e)
  simp only [twig,e,f]

omit [LinearOrder ν] [OrderBot ν] in
theorem tree_step (z : Aligned A a b) (p : Single A P a b) (l : AtRoot A a i j) (h : AtRoot A b x y)
    (fa : a.q ≤ i ∨ a.d = 0) (fb : b.q ≤ x ∨ b.d = 0) (same : a.index i = b.index x) (t : a.name A i = some k) (u : b.name A x = some n) (e : a.raw A i j ≤ b.raw A x y)
    (c : a.raw A i j = b.raw A x y → j < a.v → y < b.v) :
    Keeps (a.raw A i j) (b.raw A x y) (twig P i k) (twig P x n) := by
  have e' := leading l.whole.nonempty h.whole.nonempty e
  have f : a.name A i ≤ b.name A x := z.left.compare z.right l.direct (l.whole.nonempty.trans_le l.last)
    h.direct (h.whole.nonempty.trans_le h.last) z.positive z.positive' z.old z.same e'
  rw [t,u,Option.some_le_some] at f
  rcases f.lt_or_eq with w|rfl
  · exact .inl (Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl w))))
  exact (p l h same fa fb t u e c).imp (fun y => single_lt _ y _) (fun y => ⟨single_eq _ y.1 _,y.2⟩)

theorem frame_cut (o : A.Ordered) (l : AtRoot A a i j) (h : AtRoot A b x y)
    (e : a.raw A i a.v ≤ b.raw A x b.v) :
    a.raw A i j < b.raw A x y ∨ a.raw A i j = b.raw A x y ∧ a.raw A j a.v ≤ b.raw A y b.v := by
  unfold Side.raw at *
  rw [run_split _ _ _ l.whole.nonempty.le l.last,run_split _ _ _ h.whole.nonempty.le h.last] at e
  exact (Top.le ((top_rows o l.whole _).map _ _) ((top_rows o h.whole _).map _ _)).mp e

theorem more_right (k : a.raw A j a.v ≤ b.raw A y b.v) (h : y ≤ b.v) (v : j < a.v) : y < b.v := by
  refine h.lt_of_ne fun l => ?_
  unfold Side.raw at k
  rw [l,run_empty,run_cons _ _ _ v] at k
  exact (List.nil_lt_cons _ _).not_ge k

def Side.read (a : Side) (A : Table) (P : Parts γ β ν) := scan P (a.name A) a.u a.v

omit [OrderBot ν] in
theorem join_lt {p t : Bundle γ β ν} (u v m f : ℕ) (l : twig P i k < twig P x n) :
    join P u v i (some k) p < join P m f x (some n) t :=
  Prod.Lex.lt_iff.mpr (.inl (List.Lex.rel l))

omit [OrderBot ν] in
theorem join_eq {p t : Bundle γ β ν} (u v m f : ℕ) (l : twig P i k = twig P x n) (h : p < t) :
    join P u v i (some k) p < join P m f x (some n) t := by
  rw [join,join,l]
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp h with e|⟨e,a⟩
  · exact .inl (List.Lex.cons e)
  exact .inr ⟨congrArg (List.cons _) e,a⟩

theorem assemble (o : A.Ordered) (z : Aligned A a b) (p : Single A P a b) (w : Tails A P a b)
    (ca : a.q ≤ a.u ∨ a.d = 0) (cb : b.q ≤ b.u ∨ b.d = 0)
    (l : Partition A a.u a.v i L) (r : Partition A b.u b.v x R)
    (same : a.index i = b.index x) (e : a.raw A i a.v ≤ b.raw A x b.v) :
    Keeps (a.raw A i a.v) (b.raw A x b.v) (a.read A P L) (b.read A P R) := by
  unfold Side.read
  induction l generalizing x R with
  | nil =>
    cases r with
    | nil => exact .inr ⟨rfl,by rw [Side.raw,Side.raw,run_empty,run_empty]⟩
    | @cons x y R h t c =>
      apply Or.inl
      rw [scan_step]
      cases u : b.name A x with
      | none => exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,w.nonzero h (t.nonempty.trans_le c.bound) u⟩)
      | some => exact Prod.Lex.lt_iff.mpr (.inl (List.nil_lt_cons _ _))
  | @cons i j L h t c ih =>
    have l0 := t.nonempty.trans_le c.bound
    cases r with
    | nil => exact (lt_irrefl _ (more_right e le_rfl l0)).elim
    | @cons x y R h' t' c' =>
      have r0 := t'.nonempty.trans_le c'.bound
      have u : a.name A i ≤ b.name A x := z.left.compare z.right h l0 h' r0 z.positive
        z.positive' z.old z.same (leading l0 r0 e)
      rw [scan_step,scan_step]
      cases l1 : a.name A i with
      | none =>
        cases r1 : b.name A x with
        | none =>
          rcases w.weak h l0 h' r0 same l1 r1 e with d|⟨d,k⟩
          · exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,d⟩))
          exact .inr ⟨by rw [join,join,d],k⟩
        | some => exact .inl (Prod.Lex.lt_iff.mpr (.inl (List.nil_lt_cons _ _)))
      | some k =>
        obtain ⟨n,r1⟩ := Option.ne_none_iff_exists'.mp (show b.name A x ≠ none from by
          intro v;rw [l1,v] at u;contradiction)
        rw [r1]
        have f : AtRoot A a i j := ⟨h,t,c.bound⟩
        have g : AtRoot A b x y := ⟨h',t',c'.bound⟩
        have k0 := frame_cut o f g e
        have v : a.raw A i j ≤ b.raw A x y := k0.elim le_of_lt (fun a => a.1.le)
        have m := tree_step z p f g (ca.imp_left (·.trans h.1.left.le)) (cb.imp_left (·.trans h'.1.left.le)) same l1 r1 v (fun a => more_right ((k0.resolve_left a.not_lt).2) c'.bound)
        rcases m with m|⟨m,d⟩
        · exact .inl (join_lt _ _ _ _ m)
        have sync : a.index j = b.index y := by
          have l := congrArg List.length d
          simp only [Side.raw,run,moveWord,List.length_map,rows_length] at l
          unfold Side.index at same ⊢
          have := t.nonempty;have := t'.nonempty;omega
        rcases ih c' sync (k0.resolve_left d.not_lt).2 with u|⟨u,v⟩
        · exact .inl (join_eq _ _ _ _ m u)
        refine .inr ⟨by rw [join,join,m,u],?_⟩
        unfold Side.raw at d v ⊢
        rw [run_split _ _ _ t.nonempty.le c.bound,run_split _ _ _ t'.nonempty.le c'.bound,d,v]

theorem whole (o : A.Ordered) (z : Aligned A a b) (p : Single A P a b) (w : Tails A P a b)
    (ca : a.q ≤ a.u ∨ a.d = 0) (cb : b.q ≤ b.u ∨ b.d = 0)
    (sync : a.index (a.u+1) = b.index (b.u+1))
    (e : a.raw A (a.u+1) a.v ≤ b.raw A (b.u+1) b.v) :
    Keeps (a.raw A (a.u+1) a.v) (b.raw A (b.u+1) b.v) (all A P a.m a.u a.v) (all A P b.m b.u b.v) :=
  assemble o z p w ca cb (partition o z.left.block) (partition o z.right.block) sync e
end
end R5Z.Fee.Pieces.Forest
