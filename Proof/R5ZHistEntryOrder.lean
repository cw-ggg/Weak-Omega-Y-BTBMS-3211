import R5ZHistEntryShape
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem Blocks.ranked (h : Blocks x n k R) : Ranked (x+1) R := by
  intro P a T e p f B c U y g
  obtain ⟨i,_,⟨_,rfl,V,rfl,u⟩|⟨_,rfl,u⟩⟩ := h.slot e
  · have l : x+2*i=p := Option.some.inj f
    cases B with
    | nil =>
      obtain rfl := (List.cons.inj y).1
      rw [row_eq,bill,fee,List.replicate_succ,List.map_cons,priceRow,List.map_cons,tokens_cons,tokens_cons]
      apply le_of_lt
      apply List.Lex.rel
      apply Prod.Lex.lt_iff.mpr
      exact .inr ⟨rfl,(relKey_lt_iff _ Tree.empty _).mpr (Forest.empty_lt (by simp [forest,Tree.empty]))⟩
    | cons a B => have := (u.parents (List.cons.inj y).2 g).1;omega
  have l : x+2*i=p := Option.some.inj f
  have := (u.parents y g).1;omega

theorem Blocks.orderly (h : Blocks x n k R) : Orderly (x+1) (forest R) := by
  intro P c T e p f
  obtain ⟨i,_,⟨l,rfl,_⟩|⟨l,rfl,u⟩⟩ := h.slot e
  · have a : x+2*i=p := Option.some.inj f
    intro B c F v q G m;omega
  have a : x+2*i=p := Option.some.inj f
  subst p
  obtain ⟨V,v⟩ := existsBlocks (x+2*i+1) (n+i+1) (k-(i+1))
  rw [show x+1+P.length=x+2*i+1+1 by omega]
  apply clearOfImage (D := forest (bar (x+2*i) (n+i+3) :: V))
  have eq := v.lift (d := 1) u (Nat.le_refl _)
  have b : move (x+2*i+1) 1 (bar (x+2*i) (n+i+3)) = bar (x+2*i) (n+i+3) := by
    simp only [move,bar,mapCol_eq_map,List.map_replicate,shiftVal,if_neg (by omega : ¬ x+2*i+1 ≤ x+2*i)];rfl
  rw [Phys.shift_cols] at eq ⊢
  rw [List.map_cons,b,Tree.node.inj eq]

theorem Blocks.scan (h : Blocks x (n+1) k R) : Scanned x (fee (n+3)) R := by
  intro P a T e
  obtain ⟨i,_,⟨l,rfl,_⟩|⟨l,rfl,_⟩⟩ := h.slot e
  · by_cases v : i=0
    · subst i;right;rw [l];exact (leafBig _).trans_eq (leafCharge x).symm
    exact .inl ⟨x+2*i,rfl,by omega⟩
  by_cases v : i=0
  · subst i;right
    rw [l,row_eq,← row_eq _ _ (x+1)]
    exact (Bare.gt _).trans_eq (same_charge x _).symm
  exact .inl ⟨x+2*i,rfl,by omega⟩

theorem Blocks.high (h : Blocks x (n+1) k R) : top x (fee (n+3)) R = R :=
  (highMono (List.prefix_refl _) h.scan).eq_of_length (by
    exact le_antisymm (highMono (List.prefix_refl _) h.scan).length_le (read_high _ _ _ _).1.length_le) |>.symm

theorem Blocks.body (h : Blocks x n k R) : PhysBT.body x R = forest R := by
  have y : ∀ a ∈ R, PhysBT.below x a = true := by
    intro a m
    obtain ⟨P,T,e⟩ := List.mem_iff_append.mp m
    obtain ⟨i,_,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := h.slot e <;> exact decide_eq_true (by omega : x ≤ x+2*i)
  have l := List.takeWhile_append_of_pos y (l₂ := [])
  rw [List.append_nil] at l
  exact congrArg forest (by simpa using l)
end R5Z.HistEntry
