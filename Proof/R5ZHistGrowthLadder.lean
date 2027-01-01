import R5ZHistGrowthEntry
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 逐列只向前一号付裸，起价 n+3，每列多付一裸。 -/
inductive Ladder : ℕ → ℕ → Stack → Prop where
  | nil {x n : ℕ} : Ladder x n []
  | step {x n : ℕ} {R : Stack} : Ladder (x+1) (n+1) R → Ladder x n (bar x (n+3)::R)

theorem exists_ladder (x n k : ℕ) : ∃ R, Ladder x n R ∧ R.length = k := by
  induction k generalizing x n with
  | zero => exact ⟨[],.nil,rfl⟩
  | succ k ih =>
    obtain ⟨R,v,l⟩ := ih (x+1) (n+1)
    exact ⟨_,.step v,by rw [List.length_cons,l]⟩

theorem row_eq (x n z : ℕ) : priceRow z (bar x n) = bill x (fee n) := by
  simp only [priceRow,bar,bill,fee,List.map_replicate];rfl

theorem early_fee (x n : ℕ) : Early x (fee n) := by
  intro v m;rw [(List.mem_replicate.mp m).2];exact ⟨Tree.empty,rfl⟩

theorem sorted_fee (n : ℕ) : Noninc (fee n) := List.pairwise_replicate.mpr (.inr le_rfl)

theorem high_fee (n : ℕ) : two < fee (n+3) := by
  induction n with
  | zero => exact gt 2
  | succ n ih => exact ih.trans (gt _)

theorem key_fee (x n : ℕ) : KeyOK x (fee (n+3)) := ⟨sorted_fee _,high_fee _,early_fee _ _⟩

theorem unmarked (x n z : ℕ) : mark (priceRow z (bar x n)) = none := by
  rw [row_eq]
  cases e : mark (bill x (fee n)) with
  | none => rfl
  | some i =>
    have a := mark_after_bill (early_fee x n) [] (by simpa using e : mark (bill x (fee n) ++ []) = some i)
    have b := (mark_spec e).1
    rw [bill,List.length_map] at b;omega

theorem amount_eq (x n z : ℕ) : amount (priceRow z (bar x n)) = fee n := by
  rw [row_eq,amount,keys_bill,nu_of_noninc (sorted_fee _)]

theorem Ladder.good (u : Ladder x n R) : Fit (x+1) (forest R) ∧ Paid [] (x+1) (forest R) ∧
    Nested (x+1) (forest R) ∧ ∀ A, Sealed A (forest R) ∧ Ceilings A R := by
  induction u with
  | nil => exact ⟨fit_empty _,paid_empty _ _,nested_empty _,fun A => ⟨seal_empty _,by simp [Ceilings]⟩⟩
  | @step x n T _ ih =>
    refine ⟨fit_cons.mpr ⟨line _ _,ih.1⟩,paid_cons.mpr ⟨ticket _ _ _,ih.2.1⟩,
      nested_cons.mpr ⟨inside_bar _ _ _,ih.2.2.1⟩,fun A => ⟨seal_bar _ _ _ _ (unmarked _ _ _)
        (ih.2.2.2 _).1,ceilings_cons.mpr ⟨?_,(ih.2.2.2 _).2⟩⟩⟩
    intro _ _ m;rw [unmarked] at m;contradiction

theorem Ladder.entry (u : Ladder 0 n R) : Start [] [] (forest R) ∧ Entrance [] [] (forest R) := by
  obtain ⟨f,p,j,e⟩ := u.good
  have off : mark (priceRow 0 []) = none := rfl
  have a : Sealed [] (forest ([]::R)) := seal_cons.mpr ⟨by simp [Slots],by simp [Next,nextMin,off],(e _).1⟩
  refine ⟨⟨base.host,⟨f,(e _).1,?_⟩,?_,p⟩,⟨(e _).2,j⟩⟩
  · intro i k;change mark (priceRow 0 []) = _ at k;rw [off] at k;contradiction
  cases a with | node y _ => exact y

theorem Ladder.slot (h : Ladder x n R) (e : R = P ++ a::T) :
    a = bar (x+P.length) (n+P.length+3) ∧ Ladder (x+P.length+1) (n+P.length+1) T := by
  induction h generalizing P with
  | nil => simp at e
  | @step x n R y ih =>
    cases P with
    | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨rfl,y⟩
    | cons c P =>
      rw [List.length_cons,show x+(P.length+1)=x+1+P.length by omega,show n+(P.length+1)=n+1+P.length by omega]
      exact ih (List.cons.inj e).2

theorem Ladder.location (h : Ladder x n R) (v : Place z (forest R) B c F) :
    ∃ T, R = B ++ c::T ∧ F = PhysBT.body (z+B.length) T := by
  rcases v.cases' with ⟨T,e,r⟩|⟨P,a,T,p,H,U,e,m,g,rfl⟩
  · exact ⟨T,e,r⟩
  rw [(h.slot e).1] at m
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
  exact (empty_no_place g).elim

theorem Ladder.mapped (h : Ladder x n R) (d : ℕ) : Ladder (x+d) n (R.map (move 0 d)) := by
  induction h with
  | nil => exact .nil
  | @step x n R _ ih =>
    have e : move 0 d (bar x (n+3)) = bar (x+d) (n+3) := by
      simp only [move,bar,mapCol_eq_map,List.map_replicate,shiftVal,if_pos (Nat.zero_le x)];rfl
    rw [List.map_cons,e];apply Ladder.step
    rwa [show x+d+1=x+1+d by omega]

theorem Ladder.same (h : Ladder x n R) (k : Ladder x n T) (l : R.length=T.length) : R = T := by
  induction h generalizing T with
  | nil => exact (List.eq_nil_of_length_eq_zero l.symm).symm
  | step _ ih =>
    cases k with
    | nil => simp at l
    | step u => exact congrArg (fun v => _::v) (ih u (Nat.succ.inj l))

theorem adjacent (h : Ladder 1 n R) : ∃ T, Ladder 0 n T ∧ shift 0 1 (forest T) = forest R := by
  obtain ⟨T,v,l⟩ := exists_ladder 0 n R.length
  exact ⟨_,v,by rw [Phys.shift_cols,(v.mapped 1).same h (by simpa using l)]⟩

end R5Z.HistGrowth
