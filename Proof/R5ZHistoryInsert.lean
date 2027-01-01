import R5ZHistoryShape
/-! 首冠以前允许任意长度的真实保留高段。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {A B P R T U S : Stack} {a b c : Column} {s Q : List Key}
    {D H F V G J : Forest}

def insert (A P U : Stack) := (A ++ P) ++ U.map (move A.length P.length)

theorem insert_size (A P U : Stack) : (insert A P U).length = (A ++ U).length + P.length := by
  simp [insert];omega

theorem insert_read (h : Sound A) (P : Stack) (v : p < (A ++ U).length) :
    PhysBT.read (insert A P U) (shiftVal A.length P.length p) =
      moved A.length P.length (PhysBT.read (A ++ U) p) := by
  rw [List.length_append] at v
  rw [insert,PhysBT.read,PhysBT.read,shiftVal]
  split
  · rename_i l
    rw [List.getElem?_append_right l,List.getElem?_append_right
      (by simp [l] : (A ++ P).length ≤ p + P.length),List.length_append,Nat.add_sub_add_right,
      List.getElem?_map,List.getElem?_eq_getElem (by omega : p-A.length < U.length)]
    exact moved_inner _ l _
  rename_i l
  rw [List.getElem?_append_left (by simp;omega : p < (A ++ P).length),List.getElem?_append_left
    (not_le.mp l),List.getElem?_append_left (not_le.mp l)]
  exact (moved_old _ (not_le.mp l).le (h p (not_le.mp l))).symm

theorem insert_walk (h : Sound A) (P : Stack) (l : p < (A ++ U).length)
    (a : Walk (A ++ U) Q x p) :
    Walk (insert A P U) (fees A.length P.length Q) (shiftVal A.length P.length x)
      (shiftVal A.length P.length p) := by
  induction a with
  | stop => exact .stop
  | @next p q f g _ ih =>
    exact .next ((ker_shiftVal_strictMono _ _) f) (by rw [insert_read h _ l,moved_send,g];rfl)
      (ih (f.trans l))

theorem insert_exit (h : Sound A) (P : Stack) (e : Exit (A ++ U) c i x) :
    Exit (insert A P U) (move A.length P.length c) i (shiftVal A.length P.length x) := by
  obtain ⟨p,f,l,path,u,eq⟩ := e
  have ge : A.length ≤ (A ++ U).length := by simp
  have k := (walk_le path).trans_lt l
  rw [Exit,insert_size,moved_inner _ ge]
  simp only [moved_due,moved_parent,f,Option.map_some]
  refine ⟨_,rfl,by rw [shiftVal];split <;> omega,insert_walk h _ l path,?_,?_⟩
  · intro y m
    rw [moved,← List.map_drop] at m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
    exact (ker_shiftVal_strictMono _ _) (u a b)
  rw [insert_read h _ k,moved_rest,← eq,moved,List.map_drop]

theorem strip_insert (le : x ≤ A.length) {L : Log}
    (early : ∀ e ∈ L, Early x e.1)
    (old : PhysBT.Bound x D L (insert A P U) (move A.length P.length c) i (shift A.length P.length F)) :
    PhysBT.Bound x D L (A ++ U) c i F := by
  have l : A.length ≤ (A ++ U).length := by simp
  rw [PhysBT.Bound,insert_size,moved_inner _ l,moved_due,fees,frozen _ le _ _ early,
      ← gap_comp _ le l] at old
  exact le_of_not_gt (fun e => old.not_gt ((shift_lt_shift _ _).mpr e))

end R5Z.History
