import R5ZTreeY
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5ZTreeSY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY R5ZZoneYRun R5ZTreeY
variable {b k n x m : ℕ} {p q r u v w : Word} {g : Zones}

/-- 原前缀里可见的父位在新前缀里同时平移。 -/
def Shadow (b k : ℕ) (p q : Word) := ∀ x > b, ∀ m, owner p x = some m →
  owner q (x+k) = some (m+k)

theorem Shadow.append (a : Shadow b k p q) (u : Word) :
    Shadow b k (p ++ u) (q ++ u.map (· + k)) := by
  induction u using List.reverseRecOn with
  | nil => simpa
  | append_singleton u i ih =>
    rw [← List.append_assoc,List.map_append,← List.append_assoc]
    intro x h m e
    by_cases j : i < x
    · have f : i = m := by simpa [owner,List.reverse_append,List.find?_cons,j] using e
      subst m
      simp [owner,List.reverse_append,j]
    have f : owner (p ++ u) x = some m := by
      simpa [owner,List.reverse_append,List.find?_cons,j] using e
    simpa [owner,List.reverse_append,List.find?_cons,j] using ih x h m f

theorem shadow (p : Word) (l : 4 ≤ b) (k : ℕ) : Shadow b k [1,2,4] (p ++ [4+k]) := by
  intro x h m e
  have j : 4 < x := by omega
  have f : 4 = m := by simpa [owner,List.find?_cons,j] using e
  subst m
  simp [owner,List.reverse_append,j]

theorem low_shift (m k : ℕ) (u : Word) : lowIn (m+k) (u.map (· + k)) = lowIn m u := by
  simp [lowIn,unbias,List.map_map,Function.comp_def,Nat.add_sub_add_right]

/-- 平移并接上任意以低位开头的余串，原普通区不会吞入余串。 -/
theorem segment (a : Legal false p g) (z : Above b (render g)) (h : Shadow b k p q)
    (s : Stop (b+k) r) (l : (render g).length + r.length ≤ n) :
    ∃ j, r.length ≤ j ∧
      values (sweep false n q ((render g).map (· + k) ++ r)) = values g ++
        values (sweep false j (q ++ (render g).map (· + k)) r) := by
  induction a generalizing n q with
  | nil => exact ⟨n,by simpa [render] using l,by simp [render,values]⟩
  | @keep p g x m o f _ ih =>
    rw [render_keep,List.length_cons] at l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j,t,e⟩ := ih (n:=n) (fun _ y => z _ (.tail _ y)) (h.append [x]) (by omega)
    have d := h x (z _ List.mem_cons_self) m o
    change m+1 < x at f
    rw [render_keep,List.map_cons,List.cons_append,sweep_cons,d,values_keep]
    simp only [limit,Bool.false_eq_true,if_false,if_neg (by omega : ¬x+k ≤ m+k+1),values_keep]
    exact ⟨j,t,by simpa only [List.map_singleton,List.append_assoc,List.singleton_append] using e⟩
  | @hole p g m ds v a o stop _ ih =>
    obtain rfl := a.plain rfl
    obtain ⟨y,⟨u,c⟩,_,_⟩ := a.data
    change emit (.hole m [] v) = (m+1) :: u at c
    rw [render_hole,c,List.length_append,List.length_cons] at l
    rw [render_hole,c,List.cons_append] at z
    rw [c] at y
    have d := h _ (z _ List.mem_cons_self) _ o
    change owner q (m+1+k) = some (m+k) at d
    have bm : b ≤ m := Nat.le_of_lt_succ (z _ List.mem_cons_self)
    have high : Above (m+k) (u.map (· + k)) := by
      intro i a;obtain ⟨j,w,rfl⟩ := List.mem_map.mp a
      exact Nat.add_lt_add_right (y j (.tail _ w)) _
    have low : Stop (m+k) ((render g).map (· + k)) := by
      cases e : render g with
      | nil => simp [Stop]
      | cons i w => rw [e] at stop;simpa [Stop] using stop
    obtain ⟨f,t⟩ := cut high (stop_append low (fun _ a => (s _ a).trans (by omega)))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j,jl,e⟩ := ih (n:=n) (fun _ w => z _ (.tail _ (List.mem_append_right u w)))
      (h.append _) (by omega)
    have val : lowIn (m+k) ((m+1+k) :: u.map (· + k)) = v := by
      have eq := low_shift m k (emit (.hole m [] v))
      have r₀ : lowIn m (emit (.hole m [] v)) = v := (low_out a.point m).2.1
      rw [r₀,c] at eq;exact eq
    rw [render_hole,c,List.map_append,List.map_cons,List.append_assoc,List.cons_append,
      sweep_cons,d,values_hole]
    rw [c,List.map_cons] at e
    refine ⟨j,jl,?_⟩
    simp only [limit,Bool.false_eq_true,if_false,if_pos (by omega : m+1+k ≤ m+k+1),f,t,
      layer,values_hole,val,e,List.cons_append,List.append_assoc]
end R5ZTreeSY
