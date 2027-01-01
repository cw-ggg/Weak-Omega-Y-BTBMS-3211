import R5ZFeeRelativeOwed
/-! 原公用头、父名与包内名次的压缩回读。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

open OY.Projection
variable {K J : ℕ → Packet Word Word Word} {ok : Addr → Prop} {X : List ℕ}
local notation "S" => priceSheet A K
local notation "T" => priceSheet A J
local notation "L" => priceBook A K
local notation "V" => priceBook A J

variable (s : Anchors A) (o : A.Ordered) (e : ∀ i, A publicRow 2 i → K i = J i)
include s o e


theorem equal_bill (z : A publicRow 2 x) (b l : Addr) : privateBill L A x b l = privateBill V A x b l := by
  unfold privateBill account
  apply congrArg reduce
  rw [List.flatMap_def,List.flatMap_def];apply congrArg List.flatten;apply List.map_congr_left
  intro a u
  have p := (mem_rows.mp (List.mem_filter.mp u).1).1
  obtain ⟨w,f⟩ := same_rows s o e z p
  simp only [priceBook,book,posted,Sheet.nominal,w,f]

theorem equal_public (z : A publicRow 2 x) (stop : ℕ → ℕ) (b : Addr) :
    published L A stop b x = published V A stop b x := by
  have all (x) (a : A publicRow 2 x) (l : Addr) : laterCharge L A x (l < ·) = laterCharge V A x (l < ·) :=
    equal_later s o e a (equal_owed s o e a) (fun ⦃_ _⦄ t v => t.trans_le v)
  rw [published,published]
  cases y : principal A x with
  | none => exact all _ z b
  | some p =>
    obtain ⟨m,H⟩ := p
    have k := principal_iff.mp y
    have name := (registered s o k).mp z
    dsimp only
    have plus : (L).plus x = (V).plus x := rfl
    rw [plus]
    split
    · split
      next l =>
        obtain ⟨g,v,_,w,_⟩ := l.2
        exact all _ (s.active o name v.bit (s.positive o v.bit w).1) _
      exact all _ z _
    rw [privatePay,privatePay,equal_bill s o e z]
    split
    next l => rw [all _ (s.active o name l.2.2.bit (s.group o k.last.paid.1 k.positive))]
    rfl

theorem equal_heads (q : ℕ) (stop : ℕ → ℕ) :
    (publicSites L A q stop).map (publicHead L A stop) = (publicSites V A q stop).map (publicHead V A stop) := by
  change _ = (publicSites L A q stop).map (publicHead V A stop)
  apply List.map_congr_left
  intro i y
  classical
  have u := (of_decide_eq_true (List.mem_filter.mp y).2).1
  rw [publicHead,publicHead,rankedFees,rankedFees,equal_public s o e u]
end
end R5Z.Fee.Pieces.Forest.Relative
