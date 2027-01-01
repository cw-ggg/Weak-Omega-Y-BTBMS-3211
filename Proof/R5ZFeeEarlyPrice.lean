import R5ZFeeBeforeTest
/-! 星号高位试写在根以前的判别、价型和全部早名次。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d f x m i n : ℕ} {H h g l : Addr}

theorem issuer_before (s : A.Same B n) (l : f < n) (v : Issuer A f m h) : Issuer B f m h := by
  have w (i : ℕ) : A.BelowCol i f ↔ B.BelowCol i f := exists_congr fun _ => s l
  have b := v.last.paid
  rw [s.colEq l] at b
  exact ⟨⟨(w _).mp v.direct.1,fun ⦃_⦄ u => v.direct.2 ((w _).mpr u)⟩,
    ⟨b,fun ⦃_ _⦄ t => v.last.high ((s l).mpr t)⟩,v.positive⟩

theorem unrank_before (s : A.Same B n) (l : m < n) : unrank B m = unrank A m := by
  have e : pathOf B m = pathOf A m := by
    apply List.Pairwise.eq_of_mem_iff (path_sorted _ _) (path_sorted _ _)
    intro i
    rw [path_mem,path_mem]
    refine and_congr_right fun t => ?_
    rw [enabled,enabled,s (t.trans l),s l]
  funext i
  simp only [unrank,e]

variable (w : Window A B q d g) (o : A.Ordered) (e : publicRow ≤ g) (k : f ≤ q)
include w o e k

theorem early_test (m : ℕ) (h : Addr) :
    (after B f < limit f m h ↔ after A f < limit f m h) ∧ (Isolated B f m h ↔ Isolated A f m h) := by
  obtain ⟨H,p,t⟩ := w.raised
  have v := at_next o p.bit
  have u := at_next w.ord w.top.bit
  have l := w.last.earlier
  have s := first_lt.trans (public_lt.trans_le e)
  have y := s.trans t
  constructor
  · rcases (show q = f ∨ q = f+1 ∨ f+2 ≤ q by omega) with rfl|rfl|z
    · exact iff_of_false (test_end u s _ _) (test_end v y _ _)
    · rw [test_prev u s,test_prev v y,records_before w.same l]
    have l1 : f+1 < q+d := by omega
    have l2 : f+2 < q+d := by omega
    have a := Table.bound u
    have b := Table.bound v
    rw [test_two (by omega : f+2 < B.n),test_two (by omega : f+2 < A.n),records_before w.same l1,records_before w.same l2]
  rcases lt_or_ge (f+2) q with z|z
  · have t : f+3 < q+d := by omega
    exact ⟨isolated_before w.same.symm t m h,isolated_before w.same t m h⟩
  exact iff_of_false (not_isolated u s k z _ _) (not_isolated v y k z _ _)

variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {K L : ℕ → Packet γ β ν}

theorem early_source (v : Issuer A f m h) (eq : after A f < limit f m h → L f = K f) :
    (pricePlus B f ↔ pricePlus A f) ∧ fromPrice B L f = fromPrice A K f := by
  have t := k.trans_lt w.last.earlier
  have p := issuer_before w.same t v
  obtain ⟨a,b⟩ := early_test w o e k m h
  rw [price_plus v,price_plus p,from_price v,from_price p]
  refine ⟨and_congr (not_congr a) (not_congr b),?_⟩
  by_cases u : after A f < limit f m h
  · rw [if_pos (a.mpr u),if_pos u,eq u,decoded,decoded,unrank_before w.same ((Table.lt v.last.paid.1).trans t)]
  rw [if_neg (mt a.mp u),if_neg u]
end
end R5Z.Fee.Pieces
