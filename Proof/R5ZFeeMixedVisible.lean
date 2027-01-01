import R5ZFeeMixedJoint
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

abbrev uniform : Rule := fun _ _ => units

theorem flat_shown (o : A.Ordered) (f : Active.Flat A n) (b : i ≤ n) :
    shown A q i ↔ A.BelowCol q i ∧ A publicRow 2 i := by
  refine ⟨fun t => ⟨t.1,t.2.1⟩,?_⟩
  rintro ⟨e,z⟩
  have no ⦃x m h⦄ (a : x ≤ i) (k : Issuer A x m h) : False :=
    k.positive.ne' (f (a.trans b) k.last.paid.1)
  rw [visible_iff o e]
  refine ⟨z,fun t => ?_,?_⟩
  · obtain ⟨_,_,h,_⟩ := omission o (Table.bound z) ((Nat.zero_le _).trans_lt e.left) t
    exact no le_rfl h
  intro j _ l _
  rw [priceStop]
  cases y : principal A j with
  | none => exact l
  | some v =>
    obtain ⟨m,h⟩ := v
    exact (no l.le (principal_iff.mp y)).elim

theorem flat_check (s : Anchors A) (o : A.Ordered) (t : Anchors B) (p : B.Ordered)
    (e : A.Same B x) (a : Active.Flat A (x+1)) (b : Active.Flat B (x+1))
    (σ τ : Atlas) (q : ℕ) : Check uniform σ τ A B q x := by
  refine ⟨⟨fun ⦃_⦄ l u => flat s o u.2.1 a (Nat.lt_succ_of_le l) σ⟩,
    ⟨fun ⦃_⦄ l u => flat t p u.2.1 b (Nat.lt_succ_of_le l) τ⟩,?_⟩
  intro i k
  rw [flat_shown o a (by omega : i ≤ x+1),flat_shown p b (by omega : i ≤ x+1)]
  exact and_congr (exists_congr fun _ => e k) (e k)

variable {w a b : Expr}

theorem flat_inputs (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n)
    (c : Active.Flat (code w) (j+d+1)) (u : Active.Flat (code a) (q+d+1))
    (v : Active.Flat (code b) (j+d+1)) (j0 : (code a) publicRow 2 j) (x0 : (code w) publicRow 2 (j+d)) :
    Inputs uniform uniform (code w) (code a) (code b) q d j := by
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
  refine ⟨flat_check s o t.start p t.same (fun ⦃_ _ _⦄ k => c (k.trans (by omega))) u _ _ _,
    flat_check t.finish r.ord s o a0.common v c _ _ _,?_,?_,?_,?_⟩
  · exact (flat_shown o c (by omega)).mpr ⟨⟨_,top.bit⟩,s.active o use top.bit fee⟩
  · exact (flat_shown p u (by omega)).mpr ⟨⟨_,k.bit⟩,t.start.active p t.here k.bit (fee.trans l)⟩
  · have l0 : q < j := by omega
    have l1 : j ≤ q+d := by omega
    exact (flat_shown r.ord v (by omega)).mpr ⟨r.site l0 l1,(public_copy r q0 (fun _ => e) l0 l1).mpr j0⟩
  exact (flat_shown o c (by omega)).mpr ⟨f.all_inside o top.bit m.1 le_rfl,x0⟩

theorem flat_compressed (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n)
    (c : Active.Flat (code w) (j+d+1)) (u : Active.Flat (code a) (q+d+1))
    (v : Active.Flat (code b) (j+d+1)) (j0 : (code a) publicRow 2 j) (x0 : (code w) publicRow 2 (j+d)) :
    Compared (code w) (code a) (code b) q d j :=
  local_compressed head f top fee t (permit_empty fee t (by
    intro i m h k
    exact le_of_not_gt fun l => k.positive.ne' (c (l.le.trans (by have := f.within (code_order _);omega)) k.last.paid.1)))
    (flat_inputs head f top fee t c u v j0 x0)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
