import R5ZFeePositiveVisible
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
structure RangeOK (A : Table) (q n : ℕ) : Prop where
  access : OpenAt A q n
  low : QuietAt A q n

variable {w a b' : Expr} (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
  (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
  (t : ActualTrial w a b' q d j g n)
  (c : RangeOK (code w) q (q+d)) (u : RangeOK (code a) q (q+d))
  (v0 : RangeOK (code b') (q+d) (j+d)) (c' : RangeOK (code w) (q+d) (j+d))
  (j0 : (code a) publicRow 2 j) (x0 : (code w) publicRow 2 (j+d))
include head f top fee t c u v0 c' j0 x0

theorem inputs : Inputs uniform uniform (code w) (code a) (code b') q d j := by
  have o := code_order w
  have p := code_order a
  have r := t.window
  have s := relative head
  have y := r.last.earlier
  have use : publicAt (code w) q := t.here.imp_right ((t.same y).mpr)
  obtain ⟨_,k,l⟩ := r.raised
  obtain ⟨e,q0⟩ := s.at_public o top.bit fee
  have m := f.within o
  obtain ⟨_,h,z,pre⟩ := t.certificate
  have a0 := star_cut f o h z pre t.width'
  refine ⟨inspect s o t.start p t.same c.access u.access c.low u.low _ _,
    inspect t.finish r.ord s o a0.common v0.access c'.access v0.low c'.low _ _,?_,?_,?_,?_⟩
  · exact (visible o c.access le_rfl).mpr ⟨⟨_,top.bit⟩,s.active o use top.bit fee⟩
  · exact (visible p u.access le_rfl).mpr ⟨⟨_,k.bit⟩,t.start.active p t.here k.bit (fee.trans l)⟩
  · have l0 : q < j := by omega
    have l1 : j ≤ q+d := by omega
    exact (visible r.ord v0.access le_rfl).mpr ⟨r.site l0 l1,(public_copy r q0 (fun _ => e) l0 l1).mpr j0⟩
  exact (visible o c'.access le_rfl).mpr ⟨f.all_inside o top.bit m.1 le_rfl,x0⟩

theorem trial (perm : Permit (code a) (code b') q d) : Compared (code w) (code a) (code b') q d j :=
  local_compressed head f top fee t perm (inputs head f top fee t c u v0 c' j0 x0)

omit head f top fee t c u v0 c' j0 x0 in
theorem RangeOK.of_flat (l : Active.Flat A (x+1)) : RangeOK A q x := by
  refine ⟨fun ⦃_ _ _⦄ _ k h => ?_,fun ⦃_⦄ _ k _ => from_flat (fun ⦃_ _ _⦄ y => l (y.trans (Nat.succ_le_succ k)))⟩
  exact (h.positive.ne' (l (k.trans (Nat.le_succ _)) h.last.paid.1)).elim
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
