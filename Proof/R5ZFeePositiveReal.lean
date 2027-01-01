import R5ZFeePositiveEarly
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m v : ℕ} {h g H b : Addr}
namespace Sample
open R5Series.Figure.Affine (num)
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

theorem separated {s : Expr} {p : Bool} (w : s.val = word p) : Pairs (code s) ∧ EqualSorted (code s) := by
  have diff ⦃i j⦄ (a : 2 ≤ i) (l : i < j) (b : j < (code s).n) (e : col (code s) i = col (code s) j) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
    rw [code_n] at b
    have k := equal_root e (by omega) b
    have u : ∀ x ∈ List.range (word p).length, ∀ y ∈ List.range (word p).length, x < y → num (word p) x ≠ num (word p) y := by
      cases p <;> decide +kernel
    rw [len,w] at b
    rw [w] at k
    exact u _ (List.mem_range.mpr (l.trans b)) _ (List.mem_range.mpr b) l k
  refine ⟨fun ⦃_ _⦄ a l b _ e => (diff a (by omega) b e).elim,?_⟩
  intro x y m a h k u e
  have l := (block (code_order _) (Table.bound h.1.choose_spec)).nonempty
  exact (diff (a.trans h.1.left.le) (l.trans_eq u) (Table.bound k.1.choose_spec) e).elim

theorem instances : ∃ s t : Expr, s.val = [1,2,4,9,19,40] ∧ t.val = [1,2,4,9,23,19,41] ∧
    Pairs (code s) ∧ Sorted (code s) ∧ Pairs (code t) ∧ EqualSorted (code t) ∧
    (code s).Same (code t) 4 ∧ records (code s) 4 < records (code t) 4 ∧
    stamp (code s) 3 = stamp (code t) 3 ∧
    Review s 3 1 4 publicRow ∧ Review t 3 2 4 publicRow ∧
    ∀ σ τ, ¬ RankedHigh (fees σ (code s)) (code s) (priceStop (code s)) 3 1 ∧
      RankedHigh (fees τ (code t)) (code t) (priceStop (code t)) 3 2 ∧
      rankedFees (fees σ (code s)) (code s) (priceStop (code s)) 3 <
        rankedFees (fees τ (code t)) (code t) (priceStop (code t)) 3 ∧
      leaf σ (code s) 3 < leaf τ (code t) 3 ∧ view σ (code s) 2 < view τ (code t) 2 := by
  obtain ⟨s,w,k,f,_,_,_,_,a,_,n⟩ := negative
  obtain ⟨t,z,v,g,h,c,r,_,_,_⟩ := positive
  obtain ⟨p,_⟩ := separated (p:=false) w
  obtain ⟨b,e⟩ := separated (p:=true) z
  have s0 : s.val.take 3 = [1,2,4] := by rw [w];rfl
  have t0 : t.val.take 3 = [1,2,4] := by rw [z];rfl
  have u := exposes (relative s0) (code_order _) (relative t0) (code_order _) k v
  have y := review s0 f (top k) public_lt (.inr (pub k)) (scan_iff.mpr (local_order (relative s0) (code_order _) p a))
  obtain ⟨o,d⟩ := public_joint t0 g h c b e r (by decide +kernel) (peak v)
    (h:=Cert.single 3 0) (by decide +kernel) (by rw [v,Cert.bit];decide +kernel)
  obtain ⟨l,m,i,_⟩ := u original original
  exact ⟨s,t,w,z,p,a,b,e,l,m,i,y,o,fun σ τ => ⟨n σ,d τ,(u σ τ).2.2.2⟩⟩
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
