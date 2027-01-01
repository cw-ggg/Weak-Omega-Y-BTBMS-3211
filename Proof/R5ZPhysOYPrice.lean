import R5ZPhysOYDecode

/-! §9.1 旧价表上的单列区间。盖住同父低尾的规则直接作用于带父实槽。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
abbrev Token (α : Type) := Lex (ℕ × α)
variable {α : Type} [LinearOrder α] {A : Table} {x y i j n : ℕ} {g h : Addr}
  {U V : Column} {X Y : List ℕ} {ok : Addr → Prop} {C D : List (Token α)}
  {fee : ℕ → Addr → α}

def tag (i : ℕ) (a : α) : Token α := toLex (i,a)

def Starts (i : ℕ) (C : List (Token α)) := ∃ a T, C = tag i a :: T

theorem starts_lt (l : i < j) (a : Starts i C) (b : Starts j D) : C < D := by
  obtain ⟨u,Z,rfl⟩ := a
  obtain ⟨v,W,rfl⟩ := b
  exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl l))

/-- 先取当前实父在筛子上方的最低旧可用行，再读真正后段。 -/
noncomputable def gross (A : Table) (fee : ℕ → Addr → α) (ok : Addr → Prop) : List ℕ → List (Token α)
  | [] => []
  | i :: X => match pick A i ok with
    | none => []
    | some h => credit [tag i (fee i h)] (gross A fee (fun g => ok g ∧ h < g) X)

theorem head_pick (v : Fits A x U) (w : Head U ok n i h) : pick A i ok = some h := by
  apply pick_iff.mpr
  refine ⟨(v.shape w.bit).1,w.allow,?_⟩
  intro g z k
  rcases le_total h g with l|l
  · exact l
  exact w.least k (v.lower w.bit z l)

theorem gross_cons (v : Fits A x U) (w : Head U ok n i h) :
    gross A fee ok (i::X) = credit [tag i (fee i h)] (gross A fee (fun g => ok g ∧ h < g) X) := by
  rw [gross,head_pick v w]

/-- 完整行取旧价。最后一条真行可改付有同父首件的非空结余，至多为该行全额。 -/
inductive Pricing (A : Table) (fee : ℕ → Addr → α) :
    (Addr → Prop) → List ℕ → List (Token α) → Prop where
  | empty {ok : Addr → Prop} : Pricing A fee ok [] []
  | step {ok : Addr → Prop} {i : ℕ} {h : Addr} {X : List ℕ} {C : List (Token α)} (read : pick A i ok = some h)
      (rest : Pricing A fee (fun g => ok g ∧ h < g) X C) :
      Pricing A fee ok (i::X) (credit [tag i (fee i h)] C)
  | last {ok : Addr → Prop} {i : ℕ} {h : Addr} {C : List (Token α)} (read : pick A i ok = some h) (first : Starts i C)
      (cap : C ≤ [tag i (fee i h)]) : Pricing A fee ok [i] C

theorem gross_priced (v : Fits A x U) (t : Trace U n ok X) :
    Pricing A fee ok X (gross A fee ok X) := by
  induction t with
  | nil _ => exact .empty
  | cons w _ ih => rw [gross_cons v w]; exact .step (head_pick v w) ih

theorem Pricing.upper (p : Pricing A fee ok X C) : C ≤ gross A fee ok X := by
  induction p with
  | empty => exact le_rfl
  | step r _ ih => rw [gross,r]; exact (credit_strict _).monotone ih
  | last r _ c => rw [gross,r]; exact c

theorem first_credit {a : α} (s : Starts j D) (l : j ≤ i) :
    Starts i (credit [tag i a] D) := by
  obtain ⟨b,T,rfl⟩ := s
  rw [credit]
  split
  next e =>
    have m := Prod.Lex.lt_iff.mp e
    have z : i = j := m.elim (fun u => (u.not_ge l).elim) And.left
    subst j
    exact ⟨b,T,rfl⟩
  exact ⟨a,_,rfl⟩


theorem Pricing.starts (p : Pricing A fee ok (i::X) C) (v : Fits A x U)
    (t : Trace U n ok (i::X)) : Starts i C := by
  induction X generalizing C ok i with
  | nil =>
    cases p with
    | last _ f _ => exact f
    | step _ s => cases s; exact ⟨_,_,rfl⟩
  | cons j X ih =>
    cases p with
    | step r s =>
      cases t with
      | cons w z =>
        obtain rfl := Option.some.inj (r.symm.trans (head_pick v w))
        apply first_credit (ih s z)
        cases z with
        | cons a _ => exact w.last a.lt a.allow.1 a.bit

/-- 较小列按整价计，较大列即使末行降价，仍保留严格号。 -/
theorem gross_below (v : Fits A x U) (w : Fits A y V) (t : Trace U n ok X)
    (z : Trace V n ok Y) (p : Pricing A fee ok Y D) (l : X < Y) : gross A fee ok X < D := by
  induction t generalizing D Y with
  | nil _ =>
    cases Y with
    | nil => exact (lt_irrefl _ l).elim
    | cons i Y => obtain ⟨_,_,rfl⟩ := p.starts w z; exact List.nil_lt_cons _ _
  | @cons ok i h X a b ih =>
    cases z with
    | nil _ => exact (List.not_lt_nil _ l).elim
    | @cons _ j g Y c d =>
      rcases List.cons_lt_cons_iff.mp l with k|⟨rfl,k⟩
      · have u := Trace.cons a b
        exact starts_lt k ((gross_priced v u).starts v u) (p.starts w (.cons c d))
      obtain rfl := a.same v w c
      rw [gross_cons v a]
      cases p with
      | last _ _ _ => exact (List.not_lt_nil _ k).elim
      | step r s =>
        obtain rfl := Option.some.inj (r.symm.trans (head_pick v a))
        exact credit_strict _ (ih d s k)

theorem gross_le (v : Fits A x U) (w : Fits A y V) (t : Trace U n ok X)
    (z : Trace V n ok Y) (l : X ≤ Y) : gross A fee ok X ≤ gross A fee ok Y := by
  rcases l.eq_or_lt with rfl|k
  · exact le_rfl
  exact (gross_below v w t z (gross_priced w z) k).le

/-- §9.1 最后发送者只给整价上界。新列末行允许单件折价或非空结余。 -/
theorem price_gate (v : Fits A x U) (w : Fits A y V) (t : Trace U n ok X)
    (z : Trace V n ok Y) (p : Pricing A fee ok X C) :
    C ≤ gross A fee ok Y ↔ Dom (screen ok U) (screen ok V) n := by
  rw [trace_order v w t z]
  exact ⟨fun l => le_of_not_gt fun k => (gross_below w v z t p k).not_ge l,
    fun l => p.upper.trans (gross_le v w t z l)⟩

theorem digit_gate {s : Expr} {w : 0 < len s} {m : ℕ}
    (t : Word s w m X) (z : Word s w n Y) (p : Pricing (code s) fee (fun _ => True) X C) :
    C ≤ gross (code s) fee (fun _ => True) Y ↔ m ≤ n := by
  rw [price_gate (digit_admissible w m).fits (digit_admissible w n).fits t z p,
    full_screen,full_screen]
  exact snoc_le

theorem turn_price (v : Fits A x U) (start : ∀ ⦃g i⦄, U g i → i ≤ j)
    (a : Path A h i n) (b : Next (col A n) h j)
    (t : Trace U (j+1) (h < ·) X) (z : Trace (col A n) n (h < ·) Y)
    (p : Pricing A fee (h < ·) X C) (l : C ≤ gross A fee (h < ·) Y) : Turn A i h j U := by
  refine ⟨n,X,Y,a,b,t,z,?_⟩
  have k := t.widen (next_lt b) (fun ⦃_ _⦄ _ w => Nat.lt_succ_of_le (start w))
  exact (trace_order v (A.fits n) k z).mp ((price_gate v (A.fits n) k z p).mp l)

end
end R5Z.OY.Physical
