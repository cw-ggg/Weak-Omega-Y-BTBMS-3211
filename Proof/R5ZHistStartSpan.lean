import R5ZHistStartClose
/-! 在原件的读区内，任一同层根支出的全部早父均不晚于该根的首父。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

def Orderly (z : ℕ) (D : Forest) := ∀ P c T, D.cols = P ++ c::T →
    ∀ p, paysFirst c p → Clear p (z+P.length) (c::T)

theorem native_orderly (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Orderly (A.length+1) (Phys.body E o) := fun _ _ _ eq _ f => native_clear std st get eq f le_rfl

theorem Orderly.borders (o : Orderly (x+1) D) : Borders x D := by
  intro P c T e p f u B a H v q F m
  exact (o _ _ _ e _ f _ _ _ v _ _ m).imp_left (fun y => y.trans u)

theorem Orderly.part (o : Orderly z D) (s : P ++ F.cols <+: D.cols) : Orderly (z+P.length) F := by
  intro B c T u p f U a H v q G m
  obtain ⟨W,h⟩ := s
  rw [u,List.append_assoc,List.append_assoc,List.cons_append] at h
  rw [← List.append_assoc] at h
  have l : (forest (c::T)).cols <+: (forest (c::(T ++ W))).cols := ⟨W,rfl⟩
  obtain ⟨K,k,_⟩ := in_segment (P := []) (D := forest (c::(T ++ W)))
    (z := z+P.length+B.length) (V := forest (c::T)) l v
  rw [show z+P.length+B.length=z+(P ++ B).length by simp [Nat.add_assoc]] at k ⊢
  exact o _ _ _ h.symm _ f _ _ _ k _ _ m

theorem Orderly.back {d w : ℕ} (l : w ≤ z) (o : Orderly (z+d) (shift w d V)) : Orderly z V := by
  intro P c T e p f B a H v q G m
  have y := o (P.map (move w d)) (move w d c) (T.map (move w d))
    (by rw [PhysBT.shift_cols,e,List.map_append,List.map_cons]) _ ((first_moved w d).mpr f)
  have u := v.moveMany (show w ≤ z+P.length by omega) d
  rw [Phys.shift_cols,List.map_cons] at u
  rw [List.length_map,show z+d+P.length=z+P.length+d by omega] at y
  have t := y _ _ _ u (shiftVal w d q) (shift w d G) (by
    rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,m,rfl⟩)
  rcases t with h|h
  · exact .inl ((ker_shiftVal_strictMono w d).le_iff_le.mp h)
  right;unfold shiftVal at h;split at h <;> omega

theorem Orderly.read (o : Orderly (A.length+1) D) (d : Draw A.length b s D P R V) : Orderly (A.length+1+1) V := by
  have y := o.part d.selection.tree
  rw [List.length_append,List.length_singleton,show A.length+1+(P.length+1)=A.length+1+1+P.length by omega] at y
  exact Orderly.back (Nat.le_succ _) y

end R5Z.HistStart
