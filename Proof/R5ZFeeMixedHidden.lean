import R5ZFeeMixedOrder
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

abbrev hidden (A : Table) (q i : ℕ) := Skipped A q (pricePlus A) (priceStop A) i
abbrev omitAt (A : Table) (i : ℕ) := Omitted A (pricePlus A) (priceStop A) i

theorem spent_end (o : A.Ordered) (b : i < A.n) :
    Spent A (pricePlus A) (priceStop A) i ↔ ¬ pricePlus A i ∧ endpoint A i ≤ priceStop A i := by
  have k := price_stop_after A i
  rw [Spent,Inside,(block o b).span]
  simp [k,k.ne]

theorem no_second (o : A.Ordered) (v : omitAt A i) (u : A secondRow i j) : False := by
  have t := at_next o u
  exact v.1.2 (.inr ⟨_,by rw [price_stop_second t];exact t⟩)

theorem first_hidden (b : A.BelowCol q (q+1)) : hidden A q (q+1) ↔
    Spent A (pricePlus A) (priceStop A) (q+1) ∧ Collected A (priceStop A) q (q+1) := by
  constructor
  · rintro ⟨j,l,y,s,t⟩
    have e : j ≤ q+1 := y.elim Eq.le (fun u => u.left.le)
    obtain rfl : j = q+1 := by omega
    obtain ⟨i,a⟩ := t.resolve_left (no_first_loan b)
    have ⟨_,_,_,_,_,k⟩ := a
    have u := k.1.1.left
    have w := k.1.2 b
    obtain rfl : i = q := by omega
    exact ⟨s,a⟩
  rintro ⟨s,t⟩
  exact ⟨_,Nat.lt_succ_self _,.inl rfl,s,.inr ⟨_,t⟩⟩

theorem first_band (u : A secondRow q (q+1)) (p : LastPaid A q m h) :
    hidden A q (q+1) ↔ Spent A (pricePlus A) (priceStop A) (q+1) ∧ 0 < h.deg ∧
    ∃ g, LastPaid A (q+1) q g ∧ 0 < g.deg ∧ h.tip q 0 ≤ g ∧ g ≤ h := by
  have b : Direct A q (q+1) := ⟨⟨_,u⟩,fun ⦃_⦄ a => Nat.lt_succ_iff.mp a.left⟩
  rw [first_hidden b.1,collected_at p,FeeStar.Full,price_stop_second u,owner_band p,and_iff_right rfl,and_iff_right b]

theorem first_new (w : Window A B q d g) (o : A.Ordered)
    (high : ∀ ⦃m h⦄, A h m q → h ≤ g) : ¬ hidden A q (q+1) := by
  obtain ⟨_,p,k⟩ := w.raised
  have b := at_next o p.bit
  exact fun e => no_collection b (fun ⦃_ _⦄ z => (high z).trans_lt k)
    ((first_hidden ⟨_,b⟩).mp e).2

theorem omission (o : A.Ordered) (b : i < A.n) (l : 0 < i) (e : omitAt A i) :
    ∃ m h, Issuer A i m h ∧
      ((after A i < limit i m h ∧ endpoint A i ≤ rawStop A i m h) ∨
       (Isolated A i m h ∧ endpoint A i ≤ i+3)) := by
  have v : ∃ r g, Owner A r i g := by
    rcases e.2 with ⟨r,g,_,_,_,k⟩|⟨r,m,h,_,_,_,k⟩
    · rw [Nat.sub_add_cancel l] at k
      exact ⟨r,g,k⟩
    exact ⟨_,_,k⟩
  obtain ⟨r,g,k⟩ := v
  obtain ⟨u,h,p,z,_⟩ := owner_iff.mp k
  have a : Issuer A i r h := ⟨u,p,z⟩
  obtain ⟨w,t⟩ := (spent_end o b).mp e.1
  refine ⟨r,h,a,?_⟩
  by_cases y : after A i < limit i r h
  · exact .inl ⟨y,t.trans_eq (price_stop_strict a y)⟩
  have c : Isolated A i r h := byContradiction fun n => w ((price_plus a).mpr ⟨y,n⟩)
  exact .inr ⟨c,t.trans_eq (price_stop_isolated a c)⟩

theorem hidden_inside (o : A.Ordered) (a : A.BelowCol q x) (e : hidden A q x) :
    ∃ i, q < i ∧ i ≤ x ∧ x < priceStop A i ∧ omitAt A i := by
  obtain ⟨i,l,u,v⟩ := e
  have y := u.elim Eq.le (fun t => t.left.le)
  have b := y.trans_lt (Table.bound a.choose_spec)
  have k : x < endpoint A i := u.elim (fun t => t ▸ (block o b).nonempty)
    (fun t => (((block o b).span _).mp t).2)
  exact ⟨i,l,y,k.trans_le ((spent_end o b).mp v.1).2,v⟩
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
