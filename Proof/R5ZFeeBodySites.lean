import R5ZFeeNameTop
/-! 私片内任意一次去根读取的可见位和实号移动。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d x i u v m f : ℕ} {g h : Addr}
local notation "μ" => push q d

variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g) (pub : publicAt A q)
include w a b s o p e pub

theorem hidden_at (k : q ≤ u) (n : u < x) (l : x ≤ q+d) :
    Skipped B (u+d) (pricePlus B) (priceStop B) (x+d) ↔ Skipped A u (pricePlus A) (priceStop A) x := by
  have y (i : ℕ) (z : u < i) : Inside B (i+d) (x+d) ↔ Inside A i x := by
    rw [Inside,Inside,below_all w a b (k.trans_lt n) (k.trans z.le),Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i,t,v,r⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    have z := (y j (by omega)).mp v
    have l0 : j ≤ x := z.elim Eq.le (fun b => b.left.le)
    exact ⟨j,by omega,z,(natural_hidden w a b s o p e pub (by omega) (l0.trans l)).1.mp r⟩
  rintro ⟨i,t,v,r⟩
  have l0 : i ≤ x := v.elim Eq.le (fun b => b.left.le)
  exact ⟨i+d,by omega,(y _ t).mpr v,(natural_hidden w a b s o p e pub (k.trans_lt t) (l0.trans l)).1.mpr r⟩

theorem body_sites (k : q ≤ u) (l : v ≤ A.n) :
    bodySites B (priceStop B) (u+d) (v+d) = (bodySites A (priceStop A) u v).map (· + d) := by
  have r : List.range' (u+d+1) (v+d-(u+d+1)) = (List.range' (u+1) (v-(u+1))).map (· + d) := by
    refine List.ext_getElem (by simp only [List.length_map,List.length_range'];omega) ?_
    intro i _ _
    rw [List.getElem_map,List.getElem_range',List.getElem_range'];omega
  rw [bodySites,bodySites,r,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i t
  obtain ⟨x,y⟩ := List.mem_range'_1.mp t
  simp only [Function.comp_apply,hidden_at w a b s o p e pub k x (by omega)]

omit a b in
theorem number_moved (k : q ≤ m) (l : u+1 ≤ q+d) (r : A ground m (u+1)) (v : ℕ) :
    bodyNumber B (μ m) (u+d) (v+d) = (bodyNumber A m u v).map (push (2*q) (2*d)) := by
  have y := k.trans_lt (Table.lt r)
  have t := second_anchor_copy w s p e y l
  have z := public_copy w p (fun _ => e) y l
  rw [Nat.add_right_comm u 1 d] at t z
  simp only [bodyNumber,t,z,body_top w s o p e pub k l r,show u+d+1 < v+d ↔ u+1 < v by omega]
  split
  · cases (bodyNames A m u).getLast? with
    | none => rfl
    | some i =>
      simp only [Option.map_some,Option.some.injEq]
      unfold push;split_ifs <;> omega
  rfl
end
end R5Z.Fee.Pieces
