import R5ZSupportBTFloor

/-! 实际枚举的长度界及有限燃料的完备性。 -/
set_option maxHeartbeats 1400000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {n i j : ℕ} {F G d : Forest} {m : Mark} {bs cs : List Column}
  {a : Column} {x y : Cut}

theorem mu_app (bs cs : List Column) : mu (.node (bs ++ cs)) = mu (.node bs) + mu (.node cs) := by
  simp only [mu_eq_length_gword,gword,gwordAt,gwordCols_append_E3,List.length_append]

theorem mu_map (f : ℕ → ℕ) (F : Forest) : mu (F.map f) = mu F := by
  rw [mu_eq_length_gword,mu_eq_length_gword,gword_map,List.length_map]

theorem mu_cols (F : Forest) : mu (.node F.cols) = mu F := by cases F;rfl

theorem mu_sub (e : F.cols = bs ++ a :: cs) {v : ℕ × Forest} (w : v ∈ a) : mu v.2 < mu F :=
  mu_lt_of_colAt_E2 [] F bs.length (col:=a) (by simp [Tree.colAt,Tree.forestAt,e]) w

theorem fuel_enough (l : mu F < n) (h : m ∈ visits i F) : m ∈ visits n F := by
  induction i generalizing n F m with
  | zero => contradiction
  | succ i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨bs,c,cs,e,k⟩ := visit_iff.mp h
    refine visit_iff.mpr ⟨_,_,_,e,k.imp_left ?_⟩
    rintro ⟨es,p,G,t,u,r,y,b⟩
    have z : mu G < mu F := mu_sub e (v:=(p,G)) (by rw [r];simp)
    exact ⟨_,_,_,_,_,r,ih (by omega) y,b⟩

theorem visit_short (h : m ∈ visits i F) : mu m.rest < mu F := by
  induction i generalizing F m with
  | zero => contradiction
  | succ i ih =>
    obtain ⟨bs,c,cs,e,k⟩ := visit_iff.mp h
    rcases k with ⟨es,p,G,t,u,r,y,rfl⟩|⟨_,rfl⟩
    · exact (ih y).trans (mu_sub e (v:=(p,G)) (by rw [r];simp))
    have z := mu_pos_E2 (F:=.node [c]) (by simp [Tree.cols])
    rw [← mu_cols F,e,mu_app,show c :: cs = [c] ++ cs from rfl,mu_app]
    change mu (.node cs) < _;omega

theorem value_size (h : m ∈ visits i F) : mu m.value ≤ mu F := by
  have k := visit_short h
  have e : mu (removeBase (m.before.length+1) m.rest) ≤ mu m.rest := by
    rw [mu_eq_length_gword,word_remove,shrink,List.length_map,List.length_take,mu_eq_length_gword];omega
  have z (G : Forest) : mu (rooted G) = 1 + mu G := by
    rw [rooted,show [] :: G.cols = [[]] ++ G.cols from rfl,mu_app,mu_cols];rfl
  rw [Mark.value,material,z];omega

theorem best_cases (F : Forest) : best F = rootBT ∨
    ∃ m ∈ visits (mu F+1) F, m.pays = true ∧ best F = m.value := by
  unfold best;generalize visits _ _ = xs
  induction xs with
  | nil => exact .inl rfl
  | cons a xs ih =>
    rw [List.filter_cons];split
    · next h =>
      rw [List.foldr_cons];rcases max_choice a.value _ with u|u
      · exact .inr ⟨_,.head _,h,u⟩
      rw [u];exact ih.imp_right (by rintro ⟨m,t,y⟩;exact ⟨_,.tail _ t,y⟩)
    exact ih.imp_right (by rintro ⟨m,t,y⟩;exact ⟨_,.tail _ t,y⟩)

theorem best_size (p : DoubleBlock d) : mu (best d) ≤ mu d := by
  rcases best_cases d with k|⟨_,m,_,k⟩
  · rw [k];obtain ⟨cs,e⟩ := p.start
    exact mu_pos_E2 (by simp [e])
  rw [k];exact value_size m

theorem best_strict (p : DoubleBlock d) (h : Admission x y d) : best d < y.val.val := by
  refine (best_admitted h).lt_of_ne ?_
  intro eq
  have l := best_size p
  have k := mu_pos_E2 (F:=x.val.val) (List.length_pos_iff.mp
    (width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)))
  rw [eq,h.2.2,adjoin,mu_app,mu_cols,mu_cols,shift,mu_map] at l;omega
end R5ZSupportBT
