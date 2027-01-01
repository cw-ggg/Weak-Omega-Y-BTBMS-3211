import R5ZPhysSibling

/-! 已定价的真旧表自动把空查询的原生先序区间及同胞比较传给真行。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table)
variable {E : Forest} {c o : ColAddr} {A : Table} {S : Stack} {q m i : ℕ}
  {fee : ℕ → Addr → Key} {R : Row Key}

def Priced (A : Table) (fee : ℕ → Addr → Key) (i : ℕ) (C : List (Token Key)) :=
  ∃ X, OY.Trace (OmegaY.Normalization.Scale.col A i) i (fun _ => True) X ∧
    OY.Physical.Pricing A fee (fun _ => True) X C

def Previous (A : Table) (fee : ℕ → Addr → Key) (S : Stack) :=
  ∀ i < S.length, Priced A fee i (prices S i)

theorem head_iff (R : Row Key) (q : ℕ) : PhysBT.parent R 0 = some q ↔
    OY.Physical.Starts q (tokens R) := by
  cases R with
  | nil => simp [PhysBT.parent,OY.Physical.Starts,tokens]
  | cons a R =>
    obtain ⟨m,h⟩ := a
    constructor
    · intro x; obtain rfl := Option.some.inj (show some m = some q from x);exact ⟨_,_,rfl⟩
    rintro ⟨a,T,t⟩
    exact congrArg (fun u : Token Key => some (ofLex u).1) (List.cons.inj t).1

theorem Priced.first (z : Priced A fee i (tokens R)) (h : PhysBT.parent R 0 = some q) :
    A.BelowCol q i ∧ ∀ ⦃p⦄, A.BelowCol p i → p ≤ q := by
  obtain ⟨X,t,k⟩ := z
  obtain ⟨a,T,e⟩ := (head_iff R q).mp h
  rw [e] at k
  cases X with
  | nil => cases k
  | cons j X =>
    obtain ⟨b,D,r⟩ := k.starts (A.fits i) t
    have eq : q = j := congrArg (fun u : Token Key => (ofLex u).1) (List.cons.inj r).1
    subst j
    cases t with
    | cons g _ =>
      refine ⟨⟨_,g.bit⟩,?_⟩
      rintro p ⟨b,u⟩
      exact g.last (OmegaY.Normalization.Scale.Table.lt u) trivial u

theorem first_in (std : IsStd E) (a : (parents E c)[0]? = some q) (low : q < i)
    (r : c.resolve 0 i = some o) : ∃ p, (parents E o)[0]? = some p ∧ q ≤ p := by
  have h := std_inL std
  refine span h (k := 1) (W := []) (by decide) (List.getElem?_eq_some_iff.mp a).1 ?_ low r
  simp only [cutStart,one_ne_zero,if_false,Nat.sub_self,a,Option.getD_some];exact .refl

theorem Previous.first (old : Previous A fee S) (s : StackAt E c S)
    (r : c.resolve 0 i = some o) (a : (parents E o)[0]? = some m) :
    A.BelowCol m i ∧ ∀ ⦃p⦄, A.BelowCol p i → p ≤ m := by
  have l := ColAddr.resolve_lt r
  rw [← s.len] at l
  apply Priced.first (old i l)
  rw [s.earlier r,parent_row]; exact a

theorem Previous.live (old : Previous A fee S) (s : StackAt E c S)
    (std : IsStd E) (a : (parents E c)[0]? = some q) (low : q < i) (hi : i < S.length) :
    A.BelowCol q i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨o,r,_⟩ := s.slot i hi
    obtain ⟨p,u,l⟩ := first_in std a low r
    have t := (old.first s r u).1
    rcases l.eq_or_lt with rfl|k
    · exact t
    exact (ih p t.left k (t.left.trans hi)).trans t

theorem native_entry {V : OmegaY.Normalization.Scale.Column} {X : List ℕ}
    (std : IsStd E) (s : StackAt E c S) (old : Previous A fee S)
    (a : (parents E c)[0]? = some q) (t : OY.Trace V S.length (fun _ => True) X)
    (k : OY.Physical.Pricing A fee (fun _ => True) X (tokens (row E c))) :
    OY.Physical.PaidEntry A S.length q V fee (tokens (row E c)) := by
  refine ⟨fun ⦃_⦄ l h => old.live s std a l h,?_⟩
  intro i low hi _ last
  obtain ⟨o,r,_⟩ := s.slot i hi
  obtain ⟨p,u,l⟩ := first_in std a low r
  obtain rfl := le_antisymm l (last (old.first s r u).1)
  obtain ⟨Y,z,y⟩ := old i hi
  refine ⟨_,_,t,z,k,(native_sibling std a r u).trans ?_⟩
  rw [← s.earlier r]
  exact y.upper

end R5Z.Phys
