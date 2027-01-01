import R5ZCheckCrossBoundary

/-! 两族基本列的等秩充要条件及标准但未覆盖的双侧端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5ZCheckCross
open R5Series R5Series.Figure R5Translator
open R5PointAnchor (code Live increasing)
open R5TriProbe (R)
open OmegaY.PTO (rho child)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

variable {y : GeneratedExpr} {z : Cut}

theorem at_points : Succeeds unified (raw y z) → rho y = R z := by
  rintro ⟨_,_,a,b,e,f,g⟩
  obtain rfl : a = y := Subtype.ext (Subtype.ext e)
  obtain rfl : b = z := Subtype.ext (Subtype.ext f)
  exact g

theorem programOK (p : Program.Match y z) : Succeeds unified (raw y z) :=
  Cases.proved (Cases.ok (R5Global.Layers.ELimit.Global.base _ (Cases.program p.1)))

theorem nineOK (p : Nine.Match y z) : Succeeds unified (raw y z) := by
  apply Cases.proved;apply Cases.ok;apply R5Global.Layers.ELimit.Global.base;apply Cases.retain
  apply (peaks_iff _ _).mpr
  exact .inr ((Nine.graph Nine.ranks _ _).mp p.1)

theorem row_live (k m : ℕ) : Live (code (orow k m)) := by
  cases m with
  | zero => rw [orow,Ord.M_zero];exact ⟨_,_,_,_,Ord.codeJ _⟩
  | succ m => exact ⟨_,_,_,_,Ord.M_succ _ _⟩

theorem repeated (K m n j : ℕ) :
    let y := child (wrow (K+1) m) n
    let z := R5PointAnchor.child (orow (K+1) m) j
    (Succeeds unified (raw y z) ↔ rho y = R z) ∧
    (rho y = R z ↔ j = if n = 0 ∧ 0 < m then 0 else n+1) := by
  have p := Program.second_Y K m n
  have r := (increasing (row_live (K+1) m)).injective
  refine ⟨⟨at_points,fun h => ?_⟩,⟨fun h => r (h.symm.trans p.2.2),?_⟩⟩
  · obtain rfl := r (h.symm.trans p.2.2);exact programOK p
  rintro rfl;exact p.2.2

theorem zero_before (K j : ℕ) :
    rho (child (R5Series.nine (K+1)) 0) < R (Ord.V (K+1) j) := by
  have h : Live (code (Ord.Mk (K+1))) := ⟨_,_,_,_,Ord.codeM _⟩
  have e := R5PointAnchor.smaller h.ne 0
  rw [Ord.M_zero,← Ord.Vzero] at e
  rw [nine_zero];exact e.trans_le ((increasing (Ord.peakLive _)).monotone (Nat.zero_le _))

theorem nine_exact (K n j : ℕ) :
    let y := child (R5Series.nine (K+1)) n
    let z := R5PointAnchor.child (Ord.peak (K+1)) j
    (Succeeds unified (raw y z) ↔ rho y = R z) ∧
    (rho y = R z ↔ 0 < n ∧ j = n+1) := by
  cases n with
  | zero =>
    have e := (zero_before K j).ne
    exact ⟨⟨at_points,fun b => (e b).elim⟩,⟨fun b => (e b).elim,fun b => (Nat.lt_irrefl _ b.1).elim⟩⟩
  | succ n =>
    have h := Nine.first_Y Nine.ranks K (n+1)
    have r := (increasing (Ord.peakLive (K+1))).injective
    refine ⟨⟨at_points,fun v => ?_⟩,⟨fun v => ⟨Nat.succ_pos _,r (v.symm.trans (nine_children K n))⟩,?_⟩⟩
    · obtain rfl := r (v.symm.trans (nine_children K n));exact nineOK h
    rintro ⟨_,rfl⟩;exact nine_children K n

theorem exceptions (K : ℕ) :
    Succeeds unified (raw (child (R5Series.nine (K+1)) 0) (Ord.Jk (K+1))) ∧
    Succeeds unified (raw (five (K+1)) (Ord.V (K+1) 0)) ∧
    Succeeds unified (raw (seven (K+1)) (Ord.V (K+1) 1)) :=
  ⟨nineOK (Nine.first_Y Nine.ranks K 0),nineOK (Nine.first_B Nine.ranks K 0),
    nineOK (Nine.first_B Nine.ranks K 1)⟩

theorem missedY (K : ℕ) : ValidY (limitY K) ∧ unified.toOrdinary (limitY K) = none := by
  refine ⟨⟨R5Series.high (K+1) 10 (by omega),high_val _⟩,gapLimit le_rfl ?_⟩
  exact .cons (.rel (by omega : K+4 < K+1+4))

theorem missedB (K : ℕ) : ValidB (edge K) ∧ unified.toWeak (edge K) = none := by
  obtain ⟨x,h,_⟩ := R5PointAnchor.of_path (Ord.band_path (K+1) 2)
  refine ⟨⟨x,?_⟩,gapB le_rfl ?_⟩
  · apply R4Validity.enc_injective
    change code x = _
    rw [h,edge,R4Validity.enc_snoc]
    rw [show BTBMS.Tree.node (Program.header K) = R5TriProbe.L (K+1) from rfl,R5TriProbe.code_L]
    simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl
  change BTBMS.Tree.cmpCols compare (edge K).cols (R5TriProbe.L (K+2)).cols = .lt
  have e : ∀ t : ℕ, BTBMS.Tree.cmpCols compare
      (R5TriProbe.pairs t ++ [[(1,.empty)]]) (R5TriProbe.pairs (t+1) ++ [[(1,.empty)]]) = .lt := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold R5TriProbe.pairs
      rw [List.replicate_succ (n:=t+1),List.replicate_succ (n:=t),List.cons_append,List.cons_append,
        BTBMS.Tree.cmpCols,BTBMS.Tree.cmpCol_self];exact ih
  simp only [edge,Program.header,R5TriProbe.L,BTBMS.Tree.cols,List.cons_append,List.nil_append]
  rw [BTBMS.Tree.cmpCols,BTBMS.Tree.cmpCol_self,BTBMS.Tree.cmpCols,BTBMS.Tree.cmpCol]
  simp only [BTBMS.Tree.cmp,e];rfl

/-- USAGE.md 的三裸列样例。这里只断言双侧标准和双向未覆盖。 -/
theorem marked :
    ValidY [1,4,2,6,4,10,8] ∧ unified.toOrdinary [1,4,2,6,4,10,8] = none ∧
    ValidB (edge 0) ∧ unified.toWeak (edge 0) = none := by
  let y := child (R5PointWeak.y 2) 3
  have h : y.val.val = [1,4,2,6,4,10,8,18] := R5PointWeak.Seam.y_digits 2 3 (by decide)
  refine ⟨⟨⟨_,y.property.take 7⟩,?_⟩,gapLimit (K:=0) (by decide) (by decide),missedB 0⟩
  change y.val.val.take _ = _;rw [h];rfl

end R5ZCheckCross
