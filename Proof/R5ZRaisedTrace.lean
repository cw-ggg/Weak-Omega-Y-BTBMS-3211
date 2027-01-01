import R5ZHandOff
/-! (10.9) 的原生分界。升一保留全部不早于 q 的已有付款，再添一行给 q，
    删除给严格早父的全部剩余付款。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {A B : Table} {H g h : Addr} {q i j d x : ℕ} {X Y : List ℕ} {ok : Addr → Prop}

theorem LastPaid.peak (p : LastPaid A x i h) : Peak A x h i :=
  ⟨p.paid.1,fun s => ⟨p.high s,fun e => p.paid.2 (e ▸ s)⟩⟩

theorem peak_last (p : Peak A x h i) : LastPaid A x i h :=
  ⟨⟨p.bit,fun ⦃_⦄ b => (p.high b).2 rfl⟩,fun ⦃_ _⦄ b => (p.high b).1⟩

theorem trace_limit (e : OY.Trace (col A x) x ok X)
    (f : ∀ ⦃g i⦄, ok g → A g i x → i < q) : ∀ i ∈ X, i < q := by
  induction e with
  | nil => simp
  | cons p _ ih =>
    intro i t
    rcases List.mem_cons.mp t with rfl|t
    · exact f p.allow p.bit
    exact ih (fun ⦃_ _⦄ h => f h.1) i t

namespace Raised
variable (p : B.Peak x H q) (t : Same A p.down (x+1))
include t

theorem price (l : q ≤ i) : OY.Pays (col B x) g i ↔
    OY.Pays (col A x) g i ∨ g = H ∧ i = q := by
  have b : ∀ ⦃a k⦄, q ≤ k → (A a k x ↔ B a k x ∧ a < H) :=
    fun ⦃_ _⦄ e => (t (Nat.lt_succ_self _)).trans (p.right_iff e)
  constructor
  · intro a
    rcases (p.high a.1).1.eq_or_lt with rfl|e
    · exact .inr ⟨rfl,le_antisymm ((p.high a.1).2 rfl) l⟩
    exact .inl ⟨(b l).mpr ⟨a.1,e⟩,fun ⦃k⦄ y => le_of_not_gt fun z =>
      z.not_ge (a.2 ((b (l.trans z.le)).mp y).1)⟩
  rintro (a|⟨rfl,rfl⟩)
  · obtain ⟨e,y⟩ := (b l).mp a.1
    exact ⟨e,fun ⦃k⦄ w => le_of_not_gt fun z => z.not_ge (a.2 ((b (l.trans z.le)).mpr ⟨w,y⟩))⟩
  exact (peak_last p).paid

theorem address : A g q x ↔ Loc A q g ∧ g < H := by
  have e := (t.restrict (Nat.le_succ _)).trans p.down_same
  exact (t (Nat.lt_succ_self _)).trans (p.edge_iff.trans (and_congr_left' (e.loc p.left).symm))

theorem shared (a : OY.Head (col B x) ok x i h) (y : ok H) (l : h < H) :
    q ≤ i ∧ OY.Head (col A x) ok x i h := by
  have e : ∀ ⦃a k⦄, q ≤ k → (A a k x ↔ B a k x ∧ a < H) :=
    fun ⦃_ _⦄ z => (t (Nat.lt_succ_self _)).trans (p.right_iff z)
  have v := a.last p.left y p.bit
  refine ⟨v,a.lt,a.allow,(e v).mpr ⟨a.bit,l⟩,?_,fun ⦃_⦄ g b => a.least g ((e v).mp b).1⟩
  intro j g u b k
  exact le_of_not_gt fun z => z.not_ge (a.last u b ((e (v.trans z.le)).mp k).1)

theorem last (a : OY.Head (col B x) ok x i H) :
    i = q ∧ ∀ ⦃g k⦄, ok g → A g k x → k < q := by
  have w := le_antisymm ((p.high a.bit).2 rfl) (a.last p.left a.allow p.bit)
  subst i
  refine ⟨rfl,?_⟩
  intro g k b y
  by_contra! z
  obtain ⟨v,e⟩ := (p.right_iff z).mp ((t (Nat.lt_succ_self _)).mp y)
  obtain rfl := le_antisymm (a.last (Table.lt y) b v) z
  exact e.not_ge (a.least b v)

theorem divide (e : OY.Trace (col B x) x ok Y) (y : ok H) :
    ∃ L R, Y = L ++ [q] ∧ OY.Trace (col A x) x ok (L ++ R) ∧
      (∀ i ∈ L, q ≤ i) ∧ (∀ i ∈ R, i < q) := by
  induction e with
  | nil z => exact (z p.left y p.bit).elim
  | @cons ok i h X a u ih =>
    rcases (p.high a.bit).1.eq_or_lt with rfl|l
    · obtain ⟨rfl,b⟩ := last p t a
      obtain ⟨R,v⟩ := OY.trace_exists (A.fits x) ok x
      have z : X = [] := by
        cases u with
        | nil => rfl
        | cons b _ => exact (b.allow.2.not_ge (p.high b.bit).1).elim
      subst X
      exact ⟨[],R,rfl,v,by simp,trace_limit v b⟩
    obtain ⟨d,f⟩ := shared p t a y l
    obtain ⟨L,R,rfl,v,g,h⟩ := ih ⟨y,l⟩
    exact ⟨i::L,R,rfl,.cons f v,by simp only [List.forall_mem_cons];exact ⟨d,g⟩,h⟩

theorem compare : ∃ L R,
    OY.Trace (col A x) x (fun _ => True) (L ++ R) ∧
    OY.Trace (col B x) x (fun _ => True) (L ++ [q]) ∧
    (∀ i ∈ L, q ≤ i) ∧ (∀ i ∈ R, i < q) ∧ L ++ R < L ++ [q] := by
  obtain ⟨Y,u⟩ := OY.trace_exists (B.fits x) (fun _ => True) x
  obtain ⟨L,R,rfl,v,a,b⟩ := divide p t u trivial
  refine ⟨L,R,v,u,a,b,?_⟩
  have k : R < [q] := by
    cases R with
    | nil => exact List.Lex.nil
    | cons i R => exact List.Lex.rel (b i List.mem_cons_self)
  clear u v a b
  induction L with
  | nil => exact k
  | cons _ _ ih => exact List.Lex.cons ih

end Raised

/-- (10.9) 的源侧首差和严格比较，在真实整数升一片及其逐行付款父字上成立。 -/
theorem raise_trace {s : Expr} (w : First (code s) q d j) :
    let z := q+d
    ∃ (u : Expr) (m : ℕ) (h : Addr) (L R : List ℕ),
      s.val.take (z+1) = s.val.take z ++ [m+1] ∧
      u.val = s.val.take z ++ [m+2] ∧ Local (code u) q ∧
      (∀ g, code s g q z ↔ Loc (code s) q g ∧ g < h) ∧
      OY.Pays (col (code u) z) h q ∧
      OY.Trace (col (code s) z) z (fun _ => True) (L ++ R) ∧
      OY.Trace (col (code u) z) z (fun _ => True) (L ++ [q]) ∧
      (∀ i ∈ L, q ≤ i) ∧ (∀ i ∈ R, i < q) ∧ L ++ R < L ++ [q] := by
  obtain ⟨u,m,a,b,l,h,p,t⟩ := raise_word w
  obtain ⟨L,R,v⟩ := Raised.compare p t
  exact ⟨u,m,h,L,R,a,b,l,fun _ => Raised.address p t,(peak_last p).paid,v⟩

end R5Z.Failure
