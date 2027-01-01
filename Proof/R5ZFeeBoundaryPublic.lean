import R5ZFeeBoundaryOwed
/-! 原公用头、父名与包内名次的压缩回读。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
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

variable (s : Anchors A) (o : A.Ordered) (e : Safe A q K J)
include s o e


theorem equal_bill (l0 : q < x) (z : A publicRow 2 x) (b l : Addr) : privateBill L A x b l = privateBill V A x b l := by
  unfold privateBill account
  apply congrArg reduce
  rw [List.flatMap_def,List.flatMap_def];apply congrArg List.flatten;apply List.map_congr_left
  intro a u
  have p := (mem_rows.mp (List.mem_filter.mp u).1).1
  obtain ⟨w,f⟩ := rows_eq s o e l0 (.inl z) p
  simp only [priceBook,book,posted,Sheet.nominal,w,f]

theorem equal_public (l0 : q < x) (z : A publicRow 2 x) (stop : ℕ → ℕ) (b : Addr) :
    published L A stop b x = published V A stop b x := by
  have all (x) (l0 : q < x) (a : A publicRow 2 x) (l : Addr) : laterCharge L A x (l < ·) = laterCharge V A x (l < ·) :=
    equal_later s o e l0 a (equal_owed s o e l0 a) (fun ⦃_ _⦄ t v => t.trans_le v)
  rw [published,published]
  cases y : principal A x with
  | none => exact all _ l0 z b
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
        exact all _ (Nat.lt_succ_of_lt l0) (s.active o name v.bit (s.positive o v.bit w).1) _
      exact all _ l0 z _
    rw [privatePay,privatePay,equal_bill s o e l0 z]
    split
    next l => rw [all _ (l0.trans l.1.1.left) (s.active o name l.2.2.bit (s.group o k.last.paid.1 k.positive))]
    rfl

end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
