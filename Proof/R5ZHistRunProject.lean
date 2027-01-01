import R5ZHistRunWeak
/-! 首遇投影及最低补全把闭合性传回原栈。此前列的最低要求可能恰好落在新末列。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w z p q : ℕ} {A B P U R T : Stack} {a b c l : Column} {H V J K G : Forest}

theorem gap_shared (g : Gap w 1 A B) (s : Shared w a b) : Gap w 1 (A ++ [a]) (B ++ [b]) := by
  have u := g.append [a]
  have y := send_shared (by simp [Noninc,two]) s B.length (.inr (le_refl two))
  exact u.swap ((Agree.refl _).snoc y)

theorem last_nonempty (k : Last w l p J q H c R) (nz : J ≠ Tree.empty) :
    q = shiftVal w 1 p ∧ project w H = J ∧ H ≠ Tree.empty := by
  have t : q = shiftVal w 1 p ∧ project w H = J := by
    cases k with
    | found _ m =>
      obtain ⟨h,f⟩ := m.resolve_left (fun t => nz t.2.2)
      exact ⟨h,f.project⟩
    | whole h f _ _ => rw [f];exact ⟨h,project_shift _ _⟩
  exact ⟨t.1,t.2,fun e => nz (t.2.symm.trans (by rw [e];rfl))⟩

theorem last_slots (gap : Gap w 1 A B) (u : Slots B (move w 1 l ++ (q,H)::c))
    (v : Sealed (A ++ [l ++ [(p,K)]]) K) : Slots A (l ++ [(p,K)]) := by
  rintro ⟨d,F⟩ m
  rcases List.mem_append.mp m with y|y
  · by_cases ne : F = Tree.empty
    · subst F;exact seal_empty _
    have old := u (shiftVal w 1 d,shift w 1 F) (List.mem_append.mpr (.inl
      (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,y,rfl⟩)))
    have pair : Shared w (l ++ [(p,K)]) (move w 1 l ++ (q,H)::c) := by
      obtain ⟨X,Y,rfl⟩ := List.mem_iff_append.mp y
      refine .inr ⟨X,d,F,shift w 1 F,Y ++ [(p,K)],move w 1 Y ++ (q,H)::c,?_,?_,ne,shift_present _ ne⟩
      · rw [List.append_assoc,List.cons_append]
      simp only [move,mapCol_eq_map,List.map_append,List.map_cons,List.append_assoc,List.cons_append,shift]
    exact (gap_shared gap pair).seal.mp old
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp y)
  exact v

theorem project_sealed (gap : Gap w 1 A B) (lt : w < A.length) (v : Formed V)
    (u : Weak w B.length V) (old : Sealed B V) (cl : Closes A (project w V) G) : Sealed A G := by
  induction v generalizing A B G with
  | @node X ne ok ih =>
    by_cases empty : G = Tree.empty
    · rw [empty];exact seal_empty _
    obtain ⟨P,l,p,J,q,H,c,R,e,k,_⟩ := last_origin (.node ne ok) (.inr cl) empty
    rw [e,k.project] at cl
    rw [e] at u old
    obtain ⟨K,f,hor⟩ := final_split cl
    obtain ⟨T,rfl,_⟩ := Ended.split (.inr hor)
    let t := move w 1 l ++ (q,H)::c
    have r : t ∈ X := by rw [Tree.node.inj e];simp [t]
    have m : (q,H) ∈ t := by simp [t]
    have o := (seal_cons.mp (seal_drop (P := P.map (move w 1)) old)).1
    have tail : Finish (A ++ P ++ [l ++ [(p,K)]]) J K := f.imp_left And.right
    have inner : Sealed (A ++ P ++ [l ++ [(p,K)]]) K := by
      by_cases off : K = Tree.empty
      · rw [off];exact seal_empty _
      have t0 : J ≠ Tree.empty := by
        rintro rfl;rcases tail with y|y
        · exact off y
        exact off (Protect.close_same y .empty)
      obtain ⟨z,y,h⟩ := last_nonempty k t0
      have pair : Shared w (l ++ [(p,K)]) t := by
        exact .inr ⟨l,p,K,H,[],c,rfl,by rw [← z],off,h⟩
      have g := gap_shared (gap.append P) pair
      have z' : B.length + (P.map (move w 1)).length = A.length+P.length+1 := by
        rw [List.length_map,gap.len];omega
      have b := o _ m
      rcases f with ⟨sk,rfl⟩|f
      · have l0 := u _ _ _ (here _ _ _ _) _ _ m
        rw [z'] at l0
        have eq := skipped (by omega : w < A.length+P.length) (ok _ r _ m) (by rw [y];exact sk) l0
        rw [y] at eq
        exact g.seal.mp (by rw [← eq];exact b)
      have w' := weak_inner (P := P.map (move w 1)) u m
      rw [← show (B ++ P.map (move w 1) ++ [t]).length = B.length + (P.map (move w 1)).length + 1 by simp [Nat.add_assoc]] at w'
      exact ih _ r _ m g (by simp;omega) w' b (by rw [y];exact f)
    have h : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)) := by
      exact .inr cl
    exact splice gap old (last_raise k h) (last_seal hor (last_slots (gap.append P) o inner))

end R5Z.HistRun
