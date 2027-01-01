import R5ZFeePositiveBalance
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
variable (σ : Atlas)
local notation "R" => fees σ A

theorem directions (o : A.Ordered) (s : Anchors A) (f : FirstFrom A 2 q d j) (z : A publicRow 2 q)
    (a : A g q (q+d)) (u : secondRow < g) (l : LastPaid A q m H) (t : 0 < H.deg)
    (miss : ¬ A H q (q+d)) (rt : Returns A) (sib : (priceSheet A (Relative.cost σ A)).Siblings A)
    (extra : Absorbed (R).toSheet A q (q+d) H) (ds : Desc ((R).owed q m H)) :
    RankedHigh R A (priceStop A) q d ↔
      (R).owed q m H ≤ (R).owed (q+d) m H ∧
      tailAt R A q (q+d) ≤ Physical.scan (face R A q (q+d)) [] (total R A q) := by
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i w => by rw [Relative.cost,if_pos w]
  have v := (step_read (empty_ok A (priceSheet A (Relative.cost σ A)))
    (compute _ _ _ q H)).valid l t sib
  have r := Relative.equal_owed s o eq z l t
  obtain ⟨b,D,e⟩ := Advance.due_ne _ ((priceBook A (Relative.cost σ A)).pos _) v m
  have b0 : (R).owed q m H = mark m b :: D := r.trans e
  have r0 := returned o f l miss
  have z0 := s.active o (.inr z) a u
  have bound : ∀ v ∈ (R).owed (q+d) m H, (ofLex v).1 < q := by
    have y : (R).owed (q+d) m H = (priceBook A (Relative.cost σ A)).owed (q+d) m H :=
      Relative.equal_owed s o eq z0 r0 t
    rw [y]
    have nm := (owed_named s o sib (empty_ok _ _) z0 r0 t).wider (Table.lt l.paid.1)
    exact fun v w => (nm v w).1
  rw [criterion o s f z a u l t miss σ rt sib extra ds,(residual o f a l t miss extra b0 bound).2,le_antisymm_iff]

namespace Sample
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

theorem surplus (s : Anchors A) (o : A.Ordered) (k : A.bit = Cert.bit (grid false)) (f : FirstFrom A 2 3 1 4) :
    face R A 3 4 < credit (reduce (before (R).toSheet A 3 highRow)) [pureFee 0] ∧
    Physical.scan (face R A 3 4) [] (total R A 3) < tailAt R A 3 4 := by
  have h := difference k o f (quoteBody A (σ.fill A))
  have u : (R).owed 3 2 highRow = [mark 2 (pureFee 0)] := h.1
  have v : (R).owed 4 2 highRow = [mark 2 (pureFee 1)] := h.2
  have b : ∀ a ∈ (R).owed 4 2 highRow, (ofLex a).1 < 3 := by
    intro a w;rw [v] at w;obtain rfl := List.mem_singleton.mp w;exact (by decide : 2 < 3)
  obtain ⟨lt,e⟩ := residual o f (top k).bit (last k) (by decide) (miss k)
    (public_absorbed o s (Table.lt (pub k)) (peak k) _ _) u b
  refine ⟨lt,lt_of_not_ge fun z => ?_⟩
  have l := e.mp z
  change (R).owed 4 2 highRow ≤ (R).owed 3 2 highRow at l
  rw [u,v] at l
  exact l.not_gt (.rel (Prod.Lex.right _ (Prod.Lex.left _ _ (by decide : 0 < 1))))

theorem counterexample : ∃ w : Expr, w.val = [1,2,4,9,19,40] ∧
    FirstFrom (code w) 2 3 1 4 ∧ Sorted (code w) ∧ Review w 3 1 4 publicRow ∧
    ∀ τ, let T := fees τ (code w)
         ¬ RankedHigh T (code w) (priceStop (code w)) 3 1 ∧
         (∀ P, ¬ BilledAt P τ (code w) 3) ∧
         face T (code w) 3 4 < credit (reduce (before T.toSheet (code w) 3 highRow)) [pureFee 0] ∧
         Physical.scan (face T (code w) 3 4) [] (total T (code w) 3) < tailAt T (code w) 3 4 := by
  obtain ⟨w,e,k,f,t,z,_,_,a,r,h⟩ := negative
  have s := relative (s:=w) (by rw [e];rfl)
  obtain ⟨p,u⟩ := source3 k
  refine ⟨w,e,f,a,r,fun τ => ⟨h τ,?_,surplus τ s (code_order _) k f⟩⟩
  exact impossible s (code_order _) z p u τ rfl rfl t (by decide +kernel)
    ⟨2,highRow,by decide +kernel,by rw [k,Cert.bit];decide +kernel⟩
end Sample
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed.Positive
