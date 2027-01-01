import R5ZPhysGap

/-! (6.8) 对实际补链整件的全部匹配。没有宿主形状或低询问限制。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E F H D : Forest} {A B : Stack} {C a u : Column} {t : Trail} {c o : ColAddr}
  {i n x k p : ℕ} {log : List (List Key × Forest)}

theorem copied (base : Sound (A ++ [C])) (hx : x ≤ A.length) (early : ∀ e ∈ log, Early x e.1)
    (made : (closeLevel A.length C)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (A.length+(i+1)+1) F t k B u H)
    (old : ∀ (j q : ℕ) G U b V, C[j]? = some (q,G) → View (A.length+1) G t k U b V →
      Exit (A ++ [C] ++ U) b n x → PhysBT.Bound x D log (A ++ [C] ++ U) b n V)
    (e : Exit (atCopy A C (i+1) B) u n x) :
    PhysBT.Bound x D log (atCopy A C (i+1) B) u n H := by
  rcases supply made slot v with rfl | ⟨j,q,G,U,b,V,m,w,rfl,rfl,rfl⟩
  · exact empty_le_D3 _
  have l := filled_copies U base (d := i+1) (List.getElem?_eq_some_iff.mp made).1
  have h := old j q G U b V m w (l.exit hx e)
  change PhysBT.Bound _ _ _ (filled A C (i+1) U) _ _ _
  unfold PhysBT.Bound
  rw [l.len,moved_inner _ l.size.le,moved_due,fees,frozen _ hx _ _ early,
    ← gap_comp (i+1) hx l.size.le]
  exact shift_le_shift_D3 _ _ h

/-- 原生准入表任意位置的整件复制。输入为原版列地址和真实槽、补链中的出现、
    新栈上的同出口。允许外根是宿主本身。 -/
theorem standard_copied (std : IsStd E) (get : E.colAt c = some C)
    (r : VisibleRoot c x o) (made : (closeLevel (c.num 0) C)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (c.num 0+(i+1)+1) F t k B u H)
    (e : Exit (atCopy (visible E c) C (i+1) B) u n x) :
    H ≤ shift x ((atCopy (visible E c) C (i+1) B).length-x) (body E o) := by
  have s := actual_stack ((Tree.mem_colAddrs_iff _ _).mpr (Option.isSome_iff_exists.mpr ⟨_,get⟩))
  have l : x ≤ (visible E c).length := by
    rw [s.len]
    rcases r with z|⟨z,_⟩
    · exact (ColAddr.resolve_lt z).le
    exact z.le
  rw [← s.len] at made v
  apply copied (D := body E o) (log := []) (s.sound (std_inL std).1 get) l
    (by simp) made slot v _ e
  intro _ _ _ _ _ _ old view found
  exact (real_source std s get r old view found).le

end R5Z.Phys
