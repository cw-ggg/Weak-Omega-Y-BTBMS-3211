import R5ZFeeLeafCopy
/-! 高位星号试写的切口和两类隐藏判定，全部取自实表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g : Addr}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g)
include w a b s o p e

theorem cutAt_copy (k : q < f) (u : q ≤ m) (n : h ≠ .sky) :
    cutAt B (f+d) (μ m) (h.map (μ)) = cutAt A f m h + d := by
  have p0 : 0 < q := by omega
  have r := test_copy w a b p0 k.le m h
  have x := emptyDual_copy w a b s o p e k u h
  have y := extraLeaf_copy w a b p0 k.le m h
  have z := largeLeaf_copy w a b p0 k u n
  rw [cutAt,cutAt]
  by_cases t : after A f < limit f m h
  · rw [if_pos t,if_pos (r.mpr t),(raw_shift w a b o p0 k.le t).2]
  simp only [if_neg t,if_neg (mt r.mp t),x,y,z]
  split_ifs <;> omega

theorem priceStop_copy (pub : publicAt A q) (k : q ≤ f) (l : f ≤ q+d) : priceStop B (f+d) = priceStop A f + d := by
  rcases k.eq_or_lt with rfl|k
  · obtain ⟨H,y,t⟩ := w.raised
    have z := at_next o y.bit
    have r := (public_lt.trans_le e).trans t
    have u := (s.supplied o (s.active o pub z r) z r).1
    have u' := w.slide.carry (Nat.lt_succ_of_le w.last.earlier) u
    rw [second_fixed p,push_at,push_right (Nat.le_succ q),Nat.add_right_comm q 1 d] at u'
    rw [price_stop_second u,price_stop_second u',Nat.add_right_comm q 1 d]
  rw [priceStop,priceStop,principal_copy w a b k l]
  cases v : principal A f with
  | none => exact Nat.add_right_comm f d 1
  | some z =>
    obtain ⟨m,h⟩ := z
    have y := principal_iff.mp v
    have u := y.direct.2 ((below_shift w.slide k (Nat.lt_succ_of_le l)).mp (w.site k l))
    exact cutAt_copy w a b s o p e k u (Table.pos y.last.paid.1)

theorem natural_cuts (pub : publicAt A q) : Cuts q d (pricePlus A) (pricePlus B) (priceStop A) (priceStop B) :=
  price_cuts w a b s o p e (fun i _ _ => price_stop_after _ i) (fun _ => priceStop_copy w a b s o p e pub)

theorem natural_hidden (pub : publicAt A q) (k : q < i) (l : i ≤ q+d) :
    (Omitted B (pricePlus B) (priceStop B) (i+d) ↔ Omitted A (pricePlus A) (priceStop A) i) ∧
    (Skipped B (q+d) (pricePlus B) (priceStop B) (i+d) ↔ Skipped A q (pricePlus A) (priceStop A) i) := by
  have z := natural_cuts w a b s o p e pub
  exact ⟨w.omitted_eq a b z k l,w.skipped_eq a b z k l⟩
end
end R5Z.Fee.Pieces
