import R5ZPhysBTView

/-! 从补链实际内价中的出现回到供应费用。最低 K 的全部后体为空。 -/
set_option autoImplicit false
namespace R5Z.PhysBT
open BTBMS Scan Closure R5Z.BT

def pair (z p : ℕ) : Column := [(z,Tree.empty),(p,Tree.empty)]

theorem floor_cols (z j q : ℕ) :
    (mount z (floorFee j q)).cols = List.replicate j (pair z z) ++ [pair z q] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mount,floorFee,Tree.map,Tree.cols,List.replicate_succ,List.cons_append,Tree.mapCols] at ih ⊢
    rw [ih]; rfl

theorem floor_body {j z q k : ℕ} {F : Forest} {t : Trail} {B : Stack} {a : Column} {V : Forest}
    (eq : relKey z F = floorFee j q) (v : View (z+1) F t k B a V) : V = Tree.empty := by
  have e : F = mount z (floorFee j q) := by
    rw [← eq]; exact ((mount_relative z 0 F).trans (shift_zero _ F)).symm
  have form (c : Column) (m : c ∈ F.cols) : ∃ p, c = pair z p := by
    rw [e,floor_cols,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · exact ⟨_,(List.mem_replicate.mp m).2⟩
    · exact ⟨_,rfl⟩
  cases v with
  | here _ =>
    cases h : F.cols.drop (k+1) with
    | nil => rfl
    | cons c cs =>
      obtain ⟨p,rfl⟩ := form c (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self))
      rw [body,List.takeWhile_cons,if_neg (by simp [below,pair]; omega)]
      rfl
  | down u f inner =>
    obtain ⟨p,rfl⟩ := form _ (List.mem_of_getElem? u)
    have m := List.mem_of_getElem? f
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> cases inner <;> simp [Tree.empty,Tree.cols] at *

theorem supply {w i p k : ℕ} {c a r : Column} {F V : Forest} {t : Trail} {B : Stack}
    (made : (closeLevel w c)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (w+(i+1)+1) F t k B r V) :
    V = Tree.empty ∨ ∃ j q : ℕ, ∃ G U b H, c[j]? = some (q,G) ∧ View (w+1) G t k U b H ∧
      B = U.map (move w (i+1)) ∧ r = move w (i+1) b ∧ V = shift w (i+1) H := by
  rcases chain_height made slot with ⟨q,G,m,rfl⟩ | ⟨q,j,_,_,eq⟩
  · rw [show w+(i+1)+1 = w+1+(i+1) by omega] at v
    obtain ⟨U,b,H,h,u,e,f⟩ := v.pull (Nat.le_succ w)
    obtain ⟨j,l,eq⟩ := List.getElem_of_mem m
    exact .inr ⟨j,q,G,U,b,H,(List.getElem?_eq_getElem l).trans (congrArg some eq),h,u,e,f⟩
  · exact .inl (floor_body eq v)

end R5Z.PhysBT
