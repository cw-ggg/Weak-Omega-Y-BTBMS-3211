import R5ZHistoryPublic
/-! 只豁免真正第一父的等额最高档。抄入的费用不会产生新的豁免权限。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d i : ℕ} {A S B P R T U : Stack} {a b c l : Column} {Q : List Key} {H F : Forest}

def Eligible (x : ℕ) (S : Stack) (c : Column) (i : ℕ) :=
  PhysBT.parent (priceRow S.length c) 0 = some x → ∀ j, mark (PhysBT.read S x) = some j →
    due (PhysBT.read S x) j ≠ due (priceRow S.length c) i

theorem ordinary (l : x ≤ S.length) (k : Eligible x S c i) : ¬Pending x S c i := by
  rintro ⟨j,m,e,h,_,_,b⟩
  apply k _ j m e
  rw [h,head_relative l _ (show Early x (due (PhysBT.read S x) j) from due_early _),reply]
  apply bill_at _ _ _
  exact List.length_pos_iff.mpr (fun f => List.not_lt_nil _ (f ▸ b))

theorem eligible_iff (l : Noninc (tokens (priceRow S.length c))) (e : Exit S c i x) :
    Eligible x S c i ↔ ¬Pending x S c i := by
  have ⟨_,_,b,y,_⟩ := e
  exact ⟨ordinary ((walk_le y).trans b.le),fun t f j m h => t ⟨j,m,h,direct_mark l f e m h⟩⟩

theorem pull_eligibility (a : Copies w d S T) (h : x < w) (k : Eligible x T (move w d c) i) :
    Eligible x S c i := by
  intro f j m l
  have y := moved_inner d a.size.le c
  unfold PhysBT.row at y
  have first : PhysBT.parent (priceRow T.length (move w d c)) 0 = some x := by
    rw [a.len,y,moved_parent,f,Option.map_some,shiftVal,if_neg h.not_ge]
  apply k first j (by rw [(a.base _ h.le).1];exact m)
  rw [(a.base _ h.le).1,a.len,y,moved_due,← l]
  exact (early_fixed d h.le (due_early _)).symm

theorem read_prefix (pre : A ++ [a] <+: S) : S[A.length]?.getD [] = a := by
  obtain ⟨T,rfl⟩ := pre
  rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem sound_prefix (h : Sound T) (p : S <+: T) : Sound S := by
  obtain ⟨U,rfl⟩ := p
  intro i l
  have k := h i (by simp;omega)
  rw [List.getElem?_append_left l] at k;exact k

theorem copy_bound {D : Forest} {L : Log} (l : Copies w d S T) (h : x ≤ w)
    (early : ∀ e ∈ L, Early x e.1) (b : PhysBT.Bound x D L S c i F) :
    PhysBT.Bound x D L T (move w d c) i (shift w d F) := by
  rw [PhysBT.Bound,l.len,moved_inner d l.size.le,moved_due,fees,frozen d h _ _ early,
      ← gap_comp d h l.size.le]
  exact shift_le_shift_D3 _ _ b

end R5Z.History
