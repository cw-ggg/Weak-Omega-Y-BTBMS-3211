import R5ZPhysAllocate

/-! 单列唯一数字与实付前缀递推。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc len code code_order snoc snoc_pre)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.OY.Physical (tag Starts pick Pricing Window decode Word digit)
variable {E : Forest} {c : ColAddr} {A B : Table} {S : Stack} {q p n m x : ℕ} {b : Addr}
  {s : Expr} {w : 0 < len s} {fee : ℕ → Addr → Key} {ok : Addr → Prop}
  {X : List ℕ} {C D : List (Token Key)}

/-- 包括新开空根。全列的实父字不需要预先指定。 -/
def Readable (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr) :=
  row E c = [] ∨ ∃ q X, Allocation A fee S E c S.length (fun _ => True) (q::X) (tokens (row E c))

def Output (s : Expr) (w : 0 < len s) (fee : ℕ → Addr → Key) (C : List (Token Key)) (m : ℕ) :=
  ∃ X, Word s w m X ∧ Pricing (code s) fee (fun _ => True) X C

theorem Output.le (u : Output s w fee C m) (v : Output s w fee D n) (l : C ≤ D) : m ≤ n := by
  obtain ⟨X,t,p⟩ := u
  obtain ⟨Y,z,r⟩ := v
  exact (OY.Physical.digit_gate t z p).mp (l.trans r.upper)

theorem Output.unique (u : Output s w fee C m) (v : Output s w fee C n) : m = n :=
  le_antisymm (u.le v le_rfl) (v.le u le_rfl)

theorem Output.lt (u : Output s w fee C m) (v : Output s w fee D n) (l : m < n) : C < D :=
  lt_of_not_ge fun h => l.not_ge (v.le u h)

theorem Output.full {Y : List ℕ} (u : Word s w m X) (v : Word s w n Y) :
    OY.Physical.gross (code s) fee (fun _ => True) X ≤
      OY.Physical.gross (code s) fee (fun _ => True) Y ↔ m ≤ n :=
  OY.Physical.digit_gate u v (OY.Physical.gross_priced (OY.Physical.digit_admissible w m).fits u)

theorem append_digit (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (r : Readable (code s) fee S E c) : ∃! m, Output s w fee (tokens (row E c)) m := by
  suffices t : ∃ m, Output s w fee (tokens (row E c)) m by
    obtain ⟨m,y⟩ := t
    exact ⟨m,y,fun _ k => k.unique y⟩
  rcases r with eq | ⟨q,X,d⟩
  · have pl : OY.Physical.Plan (code s) (len s) (fun _ _ => False) := .inl rfl
    obtain ⟨m,g,_⟩ := (OY.Physical.plan_digit w).mp pl
    refine ⟨m,[],?_,by rw [eq];exact .empty⟩
    rw [Word,g]; exact .nil (fun ⦃_ _⦄ _ _ y => y)
  obtain ⟨h,L,_,placed,dec⟩ := d.placed (fun ⦃_ _⦄ _ _ => trivial) (List.suffix_refl _) rfl
  have a : (parents E c)[0]? = some q := by rw [← parent_row,head_iff];exact d.first.2
  obtain ⟨m,z,_⟩ := native_digit w std atS width old a placed (OY.Physical.decode_sound dec).2 d.pricing
  exact ⟨m,_,z.1,d.pricing⟩

theorem move_pick (same : A.Same B n) (l : q < n) (g : pick A q ok = some b) :
    pick B q ok = some b := by
  obtain ⟨a,r,z⟩ := OY.Physical.pick_iff.mp g
  exact OY.Physical.pick_iff.mpr ⟨(same.loc l).mp a,r,fun ⦃_⦄ y => z ((same.loc l).mpr y)⟩

theorem move_pricing {U : OmegaY.Normalization.Scale.Column}
    (valid : OmegaY.Normalization.Scale.Fits A x U)
    (same : A.Same B n) (l : x ≤ n) (t : OY.Trace U x ok X) (g : Pricing A fee ok X C) :
    Pricing B fee ok X C := by
  induction g with
  | empty => exact .empty
  | step r _ ih =>
    cases t with
    | cons h v =>
      obtain rfl := Option.some.inj (r.symm.trans (OY.Physical.head_pick valid h))
      exact .step (move_pick same (h.lt.trans_le l) r) (ih v)
  | last r a k =>
    cases t with
    | cons h _ => exact .last (move_pick same (h.lt.trans_le l) r) a k

theorem extend_priced (width : S.length = len s) (old : Previous (code s) fee S)
    {u : Column} (z : Output s w fee (tokens (priceRow S.length u)) m) :
    Previous (code (snoc s w m)) fee (S ++ [u]) := by
  intro i hi
  have same := (snoc_pre w m).symm
  rcases lt_or_ge i S.length with l|l
  · obtain ⟨X,t,k⟩ := old i l
    have h := l.trans_eq width
    refine ⟨X,by rw [← same.colEq h];exact t,?_⟩
    rw [prices,PhysBT.read,List.getElem?_append_left l]
    exact move_pricing ((code s).fits i) same h.le t k
  rw [List.length_append,List.length_singleton] at hi
  have e : i = S.length := by omega
  subst i
  obtain ⟨X,t,k⟩ := z
  rw [prices,PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self,
    List.getElem?_cons_zero,Option.getD_some,width]
  rw [width] at k
  exact ⟨X,t,move_pricing (OY.Physical.digit_admissible w m).fits same le_rfl t k⟩

theorem append_priced (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (r : Readable (code s) fee S E c) :
    ∃! m, Output s w fee (tokens (row E c)) m ∧
      Previous (code (snoc s w m)) fee (S ++ [raw E c]) := by
  obtain ⟨m,d,u⟩ := append_digit w std atS width old r
  refine ⟨m,⟨d,extend_priced width old ?_⟩,fun _ a => u _ a.1⟩
  rw [atS.len];exact d

end R5Z.Phys
