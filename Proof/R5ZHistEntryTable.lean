import R5ZHistEntryBeta
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem Blocks.table (h : Blocks x n k R) (len : A.length=x+1) (hi : two < s) : Table A (forest R) s := by
  intro B z P c T pos eq _ bill high
  rw [List.length_append] at pos
  have p := bill.pays hi
  have y := bill.first
  rw [← List.append_assoc] at eq
  obtain ⟨i,l,⟨v,rfl,V,rfl,_⟩|⟨v,rfl,sub⟩⟩ := h.slot eq
  · have q : x+2*i=z := Option.some.inj p
    rw [List.length_append] at v
    obtain rfl := List.eq_nil_of_length_eq_zero (show P.length=0 by omega)
    exact ⟨fun _ _ _ => empty_fixed _ _,fun j a _ => (priorZero j (by omega : x+2*i<j.x) _ _).le⟩
  have q : x+2*i=z := Option.some.inj p
  subst z
  rw [List.length_append] at v
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show P.length=1 by omega)
  have r : a = [(x+2*i,forest [bar (x+2*i+1) 1])] := by
    rw [List.append_assoc,List.singleton_append] at eq
    obtain ⟨j,_,⟨d,rfl,_⟩|⟨d,_⟩⟩ := h.slot eq
    · rw [show j=i by omega]
    omega
  subst a
  have feeEq : s = fee (n+i+3) := by
    rw [row_eq,← row_eq _ _ (x+2*i+1)] at y
    exact y.symm.trans (bill_eq _ _)
  rw [feeEq]
  refine ⟨leafFixed (A := A ++ B) (x := x+2*i) (n := n+i) (by rw [List.length_append];omega),?_⟩
  intro j a b
  cases m : k-(i+1) with
  | zero => rw [m] at sub;rw [blocks_zero.mp sub];exact empty_le_D3 _
  | succ d =>
    rw [m] at sub
    rw [sub.beta j a b,Phys.shift_cols,List.map_singleton,movedLeaf le_rfl];exact le_rfl

theorem Blocks.domain (h : Blocks 0 n k R) : Domain [] [] (Reach [] [] (forest R)) :=
  exactDomain h.entry.1 h.entry.2 h.ranked h.orderly (fun _ m => ofTable (h.table rfl (menu_ok m).2.1))

theorem Blocks.actual (h : Blocks 0 n k R) : Phys.body (forest ([]::R)) ⟨[],0⟩ = forest R := by
  have b : stays 0 = PhysBT.below 0 := by funext a;cases a with
    | nil => rfl
    | cons p a => cases p;rfl
  rw [Phys.body,show follow (forest ([]::R)) ⟨[],0⟩ = R by rfl,segment,
    show ColAddr.num 0 ⟨[],0⟩ = 0 by rfl,b]
  exact h.body
end R5Z.HistEntry
