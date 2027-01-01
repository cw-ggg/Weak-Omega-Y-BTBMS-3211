import R5ZFeeBoundaryCommon
/-! 只为实际公用发出者搬运晚根低片和绝对报价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j q d n y L : ℕ} {h g H : Addr}

local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b
theorem trial_later (o : A.Ordered) (s : Anchors A) (c : Returns A) (pub : publicAt A m) (y : Copy A f m h u v) (t : q < f) (z : 2 ≤ q) :
    Carries A ((left q d).parts A) ((right q d).parts B) m u v d := by
  intro i r i0
  have p := marked s o c y.site pub
  have l := t.trans (y.first o)
  cases k : absName A m v i with
  | none =>
    have e := p.thin o r i0 k
    change weak B (u+d) (i+d) (v+d) = weak A u i v
    rw [weak,moved_rows w a b (l.trans r.1.left),← e.thick s o z l.le,normal_move]
  | some n =>
    obtain ⟨j,l0,e⟩ := find_root o p.block r.1.left i0
    have y := (p.stem r e l0 k).rewrite w a b l.le z
    exact ⟨congrArg (fun t => (ofLex t).1) y,congrArg (fun t => (ofLex t).2) y⟩
local notation "D" => Atlas.fill (left q d) A
local notation "E" => Atlas.fill (right q d) B
variable (o : A.Ordered) (s : Anchors A) (c : Returns A) (r : Anchors B) (k : Returns B)
    (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
include o s c r k p e pub

theorem later (y : Issuer A f m h) (l : q < f) (t : after A f < limit f m h) (z : publicAt A m) :
    absoluteQuote B (quoteBody B E) (f+d) (μ m) = PacketMap.packet q d (absoluteQuote A (quoteBody A D) f m) := by
  have f0 : f ≤ q+d := by have := Table.bound y.last.paid.1;omega
  have n := y.direct.2 ((below_shift w.slide l (Nat.lt_succ_of_le f0)).mp (w.site l f0))
  have y' : Issuer B (f+d) (μ m) (h.map μ) := principal_iff.mp (by
    rw [principal_copy w a b l f0,principal_iff.mpr y];rfl)
  have t' := (test_copy w a b (by omega) l.le m h).mpr t
  have eq := (raw_shift w a b o (by omega) l.le t).1
  rw [quoteBody,quoteBody,absolute_bodies y',absolute_bodies y,← packet_rank,← bill_rank]
  congr 1
  rw [openedBodies,openedBodies,readBundles,readBundles,eq]
  simp only [List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ i
  have U : Copy A f m h u v := ⟨y,t,i⟩
  have V : Site B (μ m) (u+d) (v+d) := ⟨f+d,h.map μ,y',t',by rw [eq];exact List.mem_map_of_mem i⟩
  simp only [Function.comp_apply,moveRange,Atlas.fill,read_scan (c.place s o U.site),read_scan (k.place r w.ord V)]
  have j := scan_late w a s o p e pub (c.place s o U.site) n (Nat.lt_succ_self _)
    (trial_later w a b o s c z U l p)
  rw [Nat.add_right_comm u 1 d] at j
  exact j

theorem later_cost (y : Issuer A f m h) (l : q < f) (t : after A f < limit f m h) :
    absoluteQuote B (cost (right q d) B) (f+d) (μ m) =
      PacketMap.packet q d (absoluteQuote A (cost (left q d) A) f m) := by
  have f0 : f ≤ q+d := by have := Table.bound y.last.paid.1;omega
  rw [absoluteQuote,absoluteQuote,cost,cost,public_copy w p (fun _ => e) l f0]
  split
  next z => exact later w a b o s c r k p e pub y l t ((registered s o y).mp z)
  rfl
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
