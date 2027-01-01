import R5ZPhysHorizon

/-! 过去时点上的 (6.8)。匹配、最低后体、整件抄入均使用本次原生可见列。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E F H : Forest} {c o : ColAddr} {i j k n x p : ℕ} {S B : Stack}
    {C a u : Column} {log : List (List Key × Forest)} {t : Trail}

theorem cut_history (std : IsStd E) (s : StackAt E c S) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit S C i x) (steps : Undoes x (body E o) log)
    (later : Cleared (row E c) (query E c (i+1)) →
      TopAt x (raw E o) (body E o) ∧
      (∀ j, mark (row E o) = some j → due (row E o) j ≠ query E c (i+1)) ∧
      Local (visible E o) (raw E o :: (body E o).cols) ∧ Public (visible E o ++ raw E o :: (body E o).cols) x) :
    PhysBT.Bound x (body E o) log S C i (forest (closeLevel S.length C)) := by
  simp only [Exit,s.equation get,s.earlier r,parent_row] at e
  obtain ⟨p,a,l,path,_,eq⟩ := e
  have low := native_min_cut std a (s.walk (std_inL std) (query_pos a) l path) r eq later
  have g : raw E c = C := by rw [raw,get];rfl
  rw [PhysBT.Bound,s.len,← g]
  exact low.trans (shift_le_shift_D3 _ _ (steps.bound _))

theorem source_history (std : IsStd E) (s : StackAt E c S) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit S C i x) (steps : Undoes x (body E o) log) :
    PhysBT.Bound x (body E o) log S C i (body E c) :=
  (exits std s get r e).le.trans (shift_le_shift_D3 _ _ (steps.bound _))

theorem copied_history (std : IsStd E) (get : E.colAt c = some C)
    (r : VisibleRoot c x o) (made : (closeLevel (c.num 0) C)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (c.num 0+(i+1)+1) F t k B u H)
    (e : Exit (atCopy (visible E c) C (i+1) B) u n x) (steps : Undoes x (body E o) log) :
    PhysBT.Bound x (body E o) log (atCopy (visible E c) C (i+1) B) u n H :=
  (standard_copied std get r made slot v e).trans (shift_le_shift_D3 _ _ (steps.bound _))

end R5Z.Phys
