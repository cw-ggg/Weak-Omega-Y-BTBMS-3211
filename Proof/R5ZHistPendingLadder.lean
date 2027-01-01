import R5ZHistPendingActual
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem Bill.pays (u : Bill x s P c) (hi : two < s) : paysFirst c x := by
  apply (first_parent (x+1+P.length)).mp
  obtain ⟨L,e,_⟩ := u
  rw [e];exact bill_at _ _ _ (List.length_pos_iff.mpr (fun y => List.not_lt_nil _ (y ▸ hi)))

theorem ladderTable (h : Ladder x n R) (sz : A.length = x+1) (hi : two < s) : Table A (forest R) s := by
  intro B z P c T pos eq _ m _
  rw [← List.append_assoc] at eq
  obtain ⟨rfl,next⟩ := h.slot eq
  have p := m.pays hi
  have e : x+(B ++ P).length = z := Option.some.inj p
  rw [List.length_append] at pos e
  obtain rfl := List.eq_nil_of_length_eq_zero (show P.length = 0 by omega)
  rw [List.append_nil] at next m
  rw [List.length_nil,Nat.add_zero] at e
  subst z
  have feeEq : s = fee (n+B.length+3) := m.first.symm.trans (bill_eq _ _)
  refine ⟨fun _ _ _ => empty_fixed _ _,?_⟩
  intro j loc same
  rw [next.stops j loc (same.trans feeEq)];exact le_rfl

theorem ladderBody (h : Ladder 0 n R) : Phys.body (forest ([]::R)) ⟨[],0⟩ = forest R := by
  have b : stays 0 = PhysBT.below 0 := by funext a;cases a with
    | nil => rfl
    | cons p a => cases p;rfl
  rw [Phys.body,show follow (forest ([]::R)) ⟨[],0⟩ = R by rfl,segment,
    show ColAddr.num 0 ⟨[],0⟩ = 0 by rfl,b]
  exact h.body

/-- 每个长度都在静态域内，实际日志长度没有统一上界。 -/
theorem unbounded (k : ℕ) : ∃ R L, Ladder 0 0 R ∧ Phys.body (forest ([]::R)) ⟨[],0⟩ = forest R ∧
    (∀ s ∈ menu 0 (forest R), Table [[]] (forest R) s) ∧ Domain [] [] (Reach [] [] (forest R)) ∧
    execute [] [] (forest R) = some L ∧ Finished [] [] (forest R) L ∧ L.length = k ∧ Complete 0 (k+1) L ∧
    (Ready [] [] (forest R) ↔ k ≤ 1) ∧ (0 < k → ¬ IsStd (forest ([]::R))) := by
  obtain ⟨_,R,L,h,_,_,e,_,l,c,_,_,b,y⟩ := many k
  have tab : ∀ s ∈ menu 0 (forest R), Table [[]] (forest R) s := fun _ m => ladderTable h rfl (menu_ok m).2.1
  have dom := tableDomain h.entry.1 h.entry.2 h.ranked h.orderly tab
  obtain ⟨L',e',f⟩ := total h.entry.1 dom .start
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact ⟨R,L,h,ladderBody h,tab,dom,e,f,l,c,b,y⟩
end R5Z.HistPending
