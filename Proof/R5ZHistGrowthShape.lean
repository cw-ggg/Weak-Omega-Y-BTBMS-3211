import R5ZHistGrowthEnd
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem Ladder.orderly (h : Ladder x n R) : Orderly (x+1) (forest R) := by
  intro P c T e q pay B a H v p F m
  rw [(h.slot e).1] at pay
  have eq : x+P.length = q := Option.some.inj pay
  omega

theorem Ladder.ranked (h : Ladder x n R) : Ranked (x+1) R := by
  intro P a T e p f B c U y g
  obtain ⟨rfl,z⟩ := h.slot e
  rw [(z.slot y).1] at g
  have l : x+P.length = p := Option.some.inj f
  have r : x+P.length+1+B.length = p := Option.some.inj g
  omega

theorem Ladder.no_pay (h : Ladder x n R) (l : p < x) (z : ℕ) (Q : List Key) : Limit p z (forest R) Q := by
  intro B c H v i f
  obtain ⟨T,y,_⟩ := h.location v
  rw [(h.slot y).1] at f
  obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨d,m,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? k)
  rw [(List.mem_replicate.mp m).2] at l
  change x+B.length < x at l
  omega

theorem Ladder.front (h : Ladder x n R) : Front x (forest R) := by
  intro a m
  cases h with
  | nil => contradiction
  | @step x n R u =>
    obtain rfl : bar x (n+3) = a := Option.some.inj m
    exact limit_cons.mpr ⟨charge_bar x (n+2),u.no_pay (Nat.lt_succ_self _) _ _⟩

theorem Ladder.store (h : Ladder A.length n R) (b : Column) : Store A b (forest R) := by
  refine ⟨h.front,?_⟩
  intro P c T e _
  rw [List.length_append,List.length_append,List.length_singleton,show A.length+1+P.length=A.length+P.length+1 by omega]
  exact (h.slot e).2.front

/-- 同出口只能出现在第一列，后列实额已严格超过能经首列转出的上限。 -/
theorem Ladder.first_exit (h : Ladder 0 n R) (v : Place 1 (forest R) B c F) (e : Exit ([[]] ++ B) c i 0) :
    B = [] ∧ c = bar 0 (n+3) := by
  obtain ⟨T,y,_⟩ := h.location v
  obtain ⟨rfl,_⟩ := h.slot y
  have cap : Limit 0 1 (forest R) (budget 0 (bar 0 (n+3))) := by
    apply h.front
    cases h with
    | nil => simp at y
    | step => rfl
  have bound := exit_limit (A := []) (a := []) cap v e
  rw [List.nil_append,exit_fee e,budget,bill_eq,max_eq_right (high_fee _).le] at bound
  have j := (strictMono_nat_of_lt_succ gt).le_iff_le.mp bound
  obtain rfl := List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)
  exact ⟨rfl,rfl⟩

theorem Ladder.passing (h : Ladder 0 n R) : Passing [] [] (forest R) := by
  intro B c H i v e p f _ t
  obtain ⟨rfl,rfl⟩ := h.first_exit v e
  have r : 0 = p := Option.some.inj f
  have l := t.lt
  simp [← r] at l

theorem Ladder.direct (h : Ladder 0 n R) (k : KeyOK 0 s) : Direct [] [] (forest R) s := by
  intro P U V d
  obtain rfl := h.only k d.matched
  cases h with
  | nil => have y := d.layout;simp [Tree.cols] at y
  | @step _ n R u =>
    obtain ⟨rfl,rfl,rfl⟩ := d.same u.read
    rw [if_pos rfl]
    obtain ⟨g,x,b⟩ := port_exists (key_fee 1 n)
    exact ⟨g,x,b,(u.stops g x b).le⟩

end R5Z.HistGrowth
