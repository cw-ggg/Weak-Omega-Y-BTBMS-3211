import R5SeriesCodes

/-! 利用首个非 4 的位置和长度恢复下标，不枚举森林或搜索秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Program
open OmegaY.Expansion OmegaY.Expansion.Dynamics

def readY (s : List ℕ) : Key :=
  let K := s[1]?.getD 0 - 4
  let tail := s.drop 4
  let m := (tail.takeWhile (· == 4)).length
  let L := tail.length
  if s.length = 2 then .seed K
  else if L = 0 then .first K 0
  else if m = L then .row K (m-1)
  else if m = 1 ∧ L = 2 then .five K
  else if tail[m]? = some 2 then .first K m
  else .inner K m ((L-m)/(m+2)-1)

theorem span {α : Type} {a b : α} {p : α → Bool} (x : p a = true) (y : p b ≠ true)
    (m : ℕ) (l : List α) : ((List.replicate m a ++ b :: l).takeWhile p).length = m := by
  rw [List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg y,List.append_nil,List.length_replicate]
  intro c h; rw [List.eq_of_mem_replicate h]; exact x

theorem full {α : Type} {a : α} {p : α → Bool} (x : p a = true) (m : ℕ) :
    ((List.replicate m a).takeWhile p).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.takeWhile_cons_of_pos x,List.length_cons,ih]

theorem inner_size (K m n : ℕ) : (weak (.inner K m n)).length = 4+m+(n+1)*(m+2) := by
  rw [← weak_val]
  have t := congrArg OmegaY.Normalization.Scale.Table.n (native _ (row_size (K+1) m)
    (rep_peak (K+1) m) (n+1))
  rw [board,OmegaY.Normalization.Scale.code_n,term_n,OmegaY.Normalization.Scale.Table.border,
    show 4+m-2 = m+2 by omega] at t
  exact t

theorem inner_pre (K m n : ℕ) : ∃ t, weak (.inner K m n) = v K ++ (List.replicate m 4 ++ 3 :: t) := by
  let z := [K+4,2,K+6] ++ List.replicate m 4
  have h : ∀ i ∈ z, 0 < i := by
    intro i a
    simp [z] at a
    rcases a with rfl|rfl|rfl|a <;> omega
  obtain ⟨p⟩ := preparation_total z 4 h (by decide)
  have r := next_run (wrow (K+1) m).val (n+1)
  rw [w_val,w,List.replicate_succ',← List.append_assoc] at r
  obtain ⟨t,e⟩ := p.decremented_prefix_of_expand (by decide) (Nat.succ_pos n) r
  refine ⟨t,?_⟩
  rw [← weak_val,← List.append_assoc]
  change _ = (1 :: z) ++ (3 :: t)
  rw [List.append_assoc] at e;exact e.symm

theorem readY_inner (K m n : ℕ) : readY (weak (.inner K m n)) = .inner K m n := by
  obtain ⟨t,r⟩ := inner_pre K m n
  let s := weak (.inner K m n)
  have l := inner_size K m n
  have k : s[1]?.getD 0 - 4 = K := by simp [s,r,v]
  have u : ((s.drop 4).takeWhile (· == 4)).length = m := by
    rw [show s = _ from r];exact span (by decide) (by decide) _ _
  have mark : (s.drop 4)[m]? ≠ some 2 := by
    rw [show s.drop 4 = List.replicate m 4 ++ 3 :: t by rw [show s = _ from r];rfl,
      List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];simp
  have z : 0 < (n+1)*(m+2) := Nat.mul_pos (by omega) (by omega)
  have b : m+2 ≤ (n+1)*(m+2) := Nat.le_mul_of_pos_left _ (by omega)
  have e : (s.drop 4).length = m+(n+1)*(m+2) := by rw [List.length_drop];unfold s;omega
  change readY s = _
  change s.length = _ at l
  simp only [readY,k,u,e,if_neg mark,if_neg (by omega : s.length ≠ 2),if_neg (by omega : m+(n+1)*(m+2) ≠ 0),
    if_neg (by omega : m ≠ m+(n+1)*(m+2)),if_neg (by omega : ¬(m=1 ∧ m+(n+1)*(m+2)=2)),
    Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by omega : 0 < m+2),Nat.add_sub_cancel]

theorem bridge_pre (K m : ℕ) : ∃ t, weak (.first K (m+1)) = v K ++ (List.replicate (m+1) 4 ++ 2 :: t) := by
  let z := stem (K+1) (m+1)
  have h : ∀ i ∈ z, 0 < i := by
    intro i a
    simp [z,stem] at a
    rcases a with rfl|rfl|rfl|a <;> omega
  obtain ⟨p⟩ := preparation_total z 3 h (by decide)
  have r := next_run (three (K+1) (m+1)).val 1
  rw [val_three] at r
  obtain ⟨t,e⟩ := p.decremented_prefix_of_expand (by decide) (by decide : 0 < 1) r
  refine ⟨t,?_⟩
  rw [← weak_val,← List.append_assoc]
  rw [List.append_assoc] at e;exact e.symm

theorem readY_first (K m : ℕ) : readY (weak (.first K (m+1))) = .first K (m+1) := by
  obtain ⟨t,r⟩ := bridge_pre K m
  let s := weak (.first K (m+1))
  have k : s[1]?.getD 0 - 4 = K := by simp [s,r,v]
  have a : s.drop 4 = List.replicate (m+1) 4 ++ 2 :: t := by rw [show s = _ from r];rfl
  have u : ((s.drop 4).takeWhile (· == 4)).length = m+1 := by
    rw [a];exact span (by decide) (by decide) _ _
  have mark : (s.drop 4)[m+1]? = some 2 := by
    rw [a,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];rfl
  have l : s.length = 4+(m+1)+1*(m+1+2) := by
    have b := congrArg OmegaY.Normalization.Scale.Table.n (native _ (three_size (K+1) (m+1))
      (three_peak (K+1) (m+1)) 1)
    rw [board,OmegaY.Normalization.Scale.code_n,term_n,OmegaY.Normalization.Scale.Table.border,
      show 4+(m+1)-2 = m+1+2 by omega] at b
    unfold s;rw [← weak_val];exact b
  have e : (s.drop 4).length = 2*m+4 := by rw [List.length_drop];omega
  change readY s = _
  simp only [readY,k,u,mark,e,l,if_true]
  split_ifs <;> first | rfl | omega | contradiction

theorem readY_val (a : Key) : readY (weak a) = a := by
  cases a with
  | seed K => simp [readY,weak]
  | first K m =>
    cases m with
    | zero => simp [readY,weak,v]
    | succ m => exact readY_first K m
  | five K => simp [readY,weak,v,List.takeWhile]
  | row K m =>
    have b : (w K m).length ≠ 2 := by simp [w,v]
    have d : (w K m).drop 4 = List.replicate (m+1) 4 := rfl
    have g : (w K m)[1]?.getD 0 - 4 = K := by simp [w,v]
    rw [weak];simp only [readY,b,d,g,if_false,List.length_replicate]
    simp
  | inner K m n => exact readY_inner _ _ _

end R5Series.Program
