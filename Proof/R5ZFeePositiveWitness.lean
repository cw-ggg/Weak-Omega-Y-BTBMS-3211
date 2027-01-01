import R5ZFeePositiveFirst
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
variable {s : Expr}
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

theorem chain_sorted (k : (code s).bit = Cert.bit (grid false)) (len : (code s).n = 6) : Sorted (code s) := by
  have parent ⦃y i⦄ (l : 2 ≤ i) (d : OY.Direct (code s) i y) : y = i+1 := by
    have b := d.1.left
    have u := Table.bound d.1.choose_spec
    have e : ∀ j ∈ List.range' 3 3, (ground,j-1) ∈ grid false j := by decide +kernel
    have h : y-1 ≤ i := d.2 ⟨ground,by rw [k];exact e y (List.mem_range'_1.mpr (by omega))⟩
    omega
  intro x y i l d e v
  have a := parent l d
  have b := parent l e
  have c := (block (code_order _) (Table.bound d.1.choose_spec)).nonempty
  omega

theorem difference (k : A.bit = Cert.bit (grid false)) (o : A.Ordered) (f : FirstFrom A 2 3 1 4)
    (K : ℕ → Invoice) :
    (priceBook A K).owed 3 2 highRow = [mark 2 (pureFee 0)] ∧
    (priceBook A K).owed 4 2 highRow = [mark 2 (pureFee 1)] := by
  constructor
  · exact low_due (last k) (top k) (by decide +kernel) ⟨2,highRow,by decide +kernel,
      by rw [k,Cert.bit];decide +kernel⟩ K
  exact high_due (returned o f (last k) (miss k)) (by decide +kernel) (empty_ok _ _)
    (h:=Cert.single 4 0) (by decide +kernel) (by rw [k,Cert.bit];decide +kernel)

theorem negative : ∃ s : Expr, s.val = [1,2,4,9,19,40] ∧ (code s).bit = Cert.bit (grid false) ∧
    FirstFrom (code s) 2 3 1 4 ∧ SlotMax (code s) 4 3 publicRow ∧ (code s) publicRow 2 3 ∧
    LastPaid (code s) 3 2 highRow ∧ ¬ (code s) highRow 3 4 ∧ Sorted (code s) ∧ Review s 3 1 4 publicRow ∧
    ∀ σ, ¬ RankedHigh (fees σ (code s)) (code s) (priceStop (code s)) 3 1 := by
  obtain ⟨s,e,k,b,r⟩ := real false
  have f := first k (code_order _) b r
  have a : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have y := review a f (top k) public_lt (.inr (pub k)) (by rw [e];decide +kernel)
  refine ⟨s,e,k,f,top k,pub k,last k,miss k,chain_sorted k b,y,?_⟩
  intro σ c
  have z := (c.uncompressed.strict (last k) (by decide +kernel) (miss k)).1
  obtain ⟨u,v⟩ := difference k (code_order _) f (quoteBody (code s) (σ.fill (code s)))
  have eq := u.symm.trans (z.trans v)
  exact Nat.zero_ne_one (congrArg (fun t : Coin => (ofLex (ofLex t).2).1) (List.singleton_inj.mp eq))

theorem positive : ∃ s : Expr, s.val = [1,2,4,9,23,19,41] ∧ (code s).bit = Cert.bit (grid true) ∧
    FirstFrom (code s) 2 3 2 4 ∧ SlotMax (code s) 5 3 publicRow ∧ (code s) publicRow 2 3 ∧
    LastPaid (code s) 3 2 highRow ∧ ¬ (code s) highRow 3 5 ∧ Review s 3 2 4 publicRow ∧
    ∀ σ, RankedHigh (fees σ (code s)) (code s) (priceStop (code s)) 3 2 := by
  obtain ⟨s,e,k,b,r⟩ := real true
  have o := code_order s
  have f := first k o b r
  have a : s.val.take 3 = [1,2,4] := by rw [e];rfl
  have y := review a f (top k) public_lt (.inr (pub k)) (by rw [e];decide +kernel)
  refine ⟨s,e,k,f,top k,pub k,last k,miss k,y,?_⟩
  intro σ
  have s0 := relative a
  have u := (closed_iff o).mpr y.1
  have c := regular s0 o u
  have j := twin_siblings o (quote_at_source s0 o c σ).accepted (Boundary.twins s0 o c u σ)
  exact first_public o s0 f (pub k) (last k) (by decide +kernel) σ c j (top k) (peak k)
    (h:=Cert.single 3 0) (by decide +kernel) (by rw [k,Cert.bit];decide +kernel)
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
