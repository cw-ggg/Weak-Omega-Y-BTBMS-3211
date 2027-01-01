import R5ZPhysOYBand

/-! §9.1 在固定的物理累计上，把实付查询已扣尽的父重新插入真父路径。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
variable {α : Type} [LinearOrder α] {A : Table} {x i j q u p m : ℕ} {b h : Addr}
  {fee : ℕ → Addr → α} {C : List (Token α)} {V : Column} {L : Marks}

/-- 固定实额 W 后，每个旧位的未读回复。active 表示该次查询仍在上限内或开放。 -/
structure Replies (α : Type) where
  rest : ℕ → List (Token α)
  active : ℕ → Prop

/-- 新列每次换父的旧回复、名义价表与实际余串分别给定。 -/
structure Book (α : Type) where
  replies : ℕ → Addr → Replies α
  fee : ℕ → Addr → ℕ → Addr → α
  due : ℕ → Addr → List (Token α)

variable {G : Replies α} {B : Book α}
variable {U : Column}

omit [LinearOrder α] in
theorem pays_injective (v : Fits A x U) (f : Fits A x V)
    (d : ∀ g i, Pays U g i ↔ Pays V g i) : U = V := by
  have sub : ∀ {S T : Column}, Fits A x S → Fits A x T →
      (∀ g i, Pays S g i → Pays T g i) → ∀ g i, S g i → T g i := by
    intro S T r s e g i y
    obtain ⟨j,_,z,k⟩ := last_on (P := S g) ⟨i,(r.shape y).2,y⟩
    have p := e g j ⟨z,fun ⦃_⦄ w => k _ (r.shape w).2 w⟩
    rcases (k i (r.shape y).2 y).eq_or_lt with rfl|l
    · exact p.1
    exact (s.branch p.1 l le_rfl).mpr ((r.branch z l le_rfl).mp y)
  exact column_eq fun g i => ⟨sub v f (fun _ _ => (d _ _).mp) g i,
    sub f v (fun _ _ => (d _ _).mpr) g i⟩


def Replies.step (G : Replies α) (i j : ℕ) := G.active i ∧ Starts j (G.rest i)

def Replies.reach (G : Replies α) := Relation.ReflTransGen G.step

def Replies.bound (G : Replies α) (q p : ℕ) (C : List (Token α)) :=
  ∃ u, G.reach q u ∧ G.step u p ∧ C ≤ G.rest u

/-- 每次实付查询比较一条原生边。若首笔已扣尽，从该父在同额重查旧实付路径。
这里的 `bound` 只使用实付表，没有要求重查能走通任一条原生路径。 -/
def Coupled (A : Table) (b : Addr) (G : Replies α) : Prop :=
  ∀ ⦃q i⦄, G.step q i → ∃ m, Next (col A q) b m ∧
    (i = m ∨ (i < m ∧ G.bound m i (G.rest q)))

/-- 仅在两种查询的首父相同时，比较该旧位的实付与名义余字。 -/
def Ceiling (A : Table) (b : Addr) (G : Replies α) (fee : ℕ → Addr → α) : Prop :=
  ∀ ⦃q i⦄, G.step q i → Next (col A q) b i →
    ∃ Y, Trace (col A q) q (b < ·) Y ∧ G.rest q ≤ gross A fee (b < ·) Y

/-- 原实付边在原生表上细分为若干步，最后发送者的实付回复只会增大。 -/
theorem Coupled.refine (c : Coupled A b G) (s : G.step q p) :
    ∃ u, Path A b q u ∧ Next (col A u) b p ∧ G.step u p ∧ G.rest q ≤ G.rest u := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    obtain ⟨m,d,rfl|⟨_,v,t,e,k⟩⟩ := c s
    · exact ⟨q,.refl,d,s,le_rfl⟩
    have z : Path A b m v := by
      clear e k
      induction t with
      | refl => exact .refl
      | tail _ y a =>
        obtain ⟨j,f,r,_⟩ := ih _ ((path_le a).trans_lt (next_lt d)) y
        exact (a.trans f).tail r
    obtain ⟨u,a,r,w,h⟩ := ih v ((path_le z).trans_lt (next_lt d)) e
    exact ⟨u,.head d (z.trans a),r,w,k.trans h⟩

theorem Coupled.path (c : Coupled A b G) (t : G.reach q p) : Path A b q p := by
  induction t with
  | refl => exact .refl
  | tail _ z ih =>
    obtain ⟨_,a,d,_⟩ := c.refine z
    exact (ih.trans a).tail d

theorem Coupled.last (c : Coupled A b G) (d : Ceiling A b G fee) (y : G.bound q p C) :
    ∃ u Y, Path A b q u ∧ Next (col A u) b p ∧
      Trace (col A u) u (b < ·) Y ∧ C ≤ gross A fee (b < ·) Y := by
  obtain ⟨v,t,s,e⟩ := y
  obtain ⟨u,a,r,w,h⟩ := c.refine s
  obtain ⟨Y,z,l⟩ := d w r
  exact ⟨u,Y,(c.path t).trans a,r,z,e.trans (h.trans l)⟩

/-- 同一次换父在已分配的真行和实付账上的检验。各次允许有不同的旧表累计。 -/
structure PaidTurn (A : Table) (q : ℕ) (b : Addr) (p : ℕ) (V : Column)
    (G : Replies α) (fee : ℕ → Addr → α) (C : List (Token α)) : Prop where
  localStep : Coupled A b G
  old : Ceiling A b G fee
  payment : ∃ X, Trace V (p+1) (b < ·) X ∧ Pricing A fee (b < ·) X C ∧ G.bound q p C

theorem PaidTurn.turn (s : PaidTurn A q b p V G fee C)
    (v : Fits A x V) (f : First V p h) : Turn A q b p V := by
  obtain ⟨X,t,k,y⟩ := s.payment
  obtain ⟨_,_,a,r,z,l⟩ := s.localStep.last s.old y
  exact turn_price v (fun ⦃_ _⦄ w => f.last w) a r t z k l

/-- 未假设逐段的原生可达性，也未假设任意余列已合格。 -/
inductive Paid (A : Table) (B : Book α) : ℕ → Addr → Marks → Prop where
  | stop {q : ℕ} {b : Addr} (loc : Loc A q b) : Paid A B q b []
  | more {q p : ℕ} {b h : Addr} {L : Marks}
      (loc : Loc A q b) (rise : b < h)
      (pay : PaidTurn A q b p (fill A p h L) (B.replies q b) (B.fee q b) (B.due q b))
      (rest : Paid A B p h L) : Paid A B q b ((p,h)::L)

theorem Paid.runs (o : A.Ordered) (s : Paid A B q b L) : Runs A q b L := by
  induction s with
  | stop loc => exact .stop loc
  | more loc e z _ ih =>
    exact .more loc e (z.turn (ih.core o (Nat.lt_succ_self _)).1 ih.first) ih

structure PaidEntry (A : Table) (x q : ℕ) (U : Column) (fee : ℕ → Addr → α) (C : List (Token α)) : Prop where
  live : ∀ ⦃i⦄, q < i → i < x → A.BelowCol q i
  siblings : ∀ ⦃i⦄, q < i → i < x → A.BelowCol q i → (∀ ⦃j⦄, A.BelowCol j i → j ≤ q) →
    ∃ X Y, Trace U x (fun _ => True) X ∧ Trace (col A i) i (fun _ => True) Y ∧
      Pricing A fee (fun _ => True) X C ∧ C ≤ gross A fee (fun _ => True) Y

theorem PaidEntry.entry (t : PaidEntry A x q V fee C) (v : Fits A x V) : Entry A x q V := by
  refine ⟨t.live,?_⟩
  intro i l k w a
  obtain ⟨X,Y,u,z,p,c⟩ := t.siblings l k w a
  have y := z.widen k.le fun ⦃_ _⦄ _ r => Table.lt r
  exact ⟨X,Y,u,z,(trace_order v (A.fits i) u y).mp ((price_gate v (A.fits i) u y p).mp c)⟩

/-- 由实付路径、上限内的单步核对和末笔区间，得到唯一数字，逐行父号无增减。 -/
theorem paid_digit {s : Expr} (w : 0 < len s) (l : q < len s)
    (z : Paid (code s) B q b L) (t : PaidEntry (code s) (len s) q (fill (code s) q b L) fee C) :
    ∃! m, ∀ g i, Pays (digit s w m) g i ↔ Event (code s) ((q,b)::L) g i := by
  have o := code_order s
  have r := z.runs o
  have e := t.entry (r.core o l).1
  obtain ⟨m,y,u⟩ := (plan_digit w).mp (.inr ⟨q,b,L,l,r,e,rfl⟩)
  refine ⟨m,fun g i => by rw [y]; exact r.events o,?_⟩
  intro n a
  apply u n
  have v := (digit_admissible w n).fits
  have f := (r.core o l).1
  exact pays_injective v f fun g i => (a g i).trans (r.events o).symm

end R5Z.OY.Physical
