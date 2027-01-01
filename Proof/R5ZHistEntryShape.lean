import R5ZHistEntryBlocks
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem leafNoMark (x : ℕ) : mark (priceRow (x+1) ([(x,forest [bar (x+1) 1])])) = none := by
  have key : relKey (x+1) (forest [bar (x+1) 1]) = relKey x (forest [bar x 1]) := by
    simp [relKey,bar,Tree.empty,Tree.map,Tree.mapCols,Tree.mapCol]
  simp only [priceRow,List.map_cons,List.map_nil,key]
  have earlyOne : Early x [relKey x (forest [bar x 1])] := by
    intro a u;exact ⟨_,List.mem_singleton.mp u⟩
  cases y : mark [(x,relKey x (forest [bar x 1]))] with
  | none => rfl
  | some i =>
    have a := mark_after_bill earlyOne [] y
    have b := (mark_spec y).1
    simp only [List.length_singleton] at a b;omega

theorem Blocks.good (h : Blocks x n k R) : Fit (x+1) (forest R) ∧ Paid [] (x+1) (forest R) ∧
    Nested (x+1) (forest R) ∧ ∀ A : Stack, A.length=x+1 → Sealed A (forest R) ∧ Ceilings A R := by
  induction k generalizing x n R with
  | zero =>
    rw [blocks_zero.mp h]
    exact ⟨fit_empty _,paid_empty _ _,nested_empty _,fun A _ => ⟨seal_empty _,by simp [Ceilings]⟩⟩
  | succ k ih =>
    obtain ⟨T,rfl,sub⟩ := blocks_step.mp h
    obtain ⟨f,p,y,u⟩ := ih sub
    refine ⟨fit_cons.mpr ⟨richLine x,fit_cons.mpr ⟨barLine (by omega) _,f⟩⟩,
      paid_cons.mpr ⟨richTicket _,paid_cons.mpr ⟨ticket _ _ _,p⟩⟩,
      nested_cons.mpr ⟨richInside _,nested_cons.mpr ⟨inside_bar _ _ _,y⟩⟩,?_⟩
    intro A l
    obtain ⟨cl,cap⟩ := u (A ++ [[(x,forest [bar (x+1) 1])]] ++ [bar x (n+3)]) (by simp [l])
    refine ⟨sealRich _ l (seal_bar _ _ _ _ (unmarked _ _ _) cl),
      ceilings_cons.mpr ⟨?_,ceilings_cons.mpr ⟨?_,cap⟩⟩⟩
    · intro _ _ m;rw [l,leafNoMark] at m;contradiction
    intro _ _ m;rw [unmarked] at m;contradiction
theorem Blocks.entry (u : Blocks 0 n k R) : Start [] [] (forest R) ∧ Entrance [] [] (forest R) := by
  obtain ⟨f,p,j,e⟩ := u.good
  have off : mark (priceRow 0 []) = none := rfl
  have a : Sealed [] (forest ([]::R)) := seal_cons.mpr ⟨by simp [Slots],by simp [Next,nextMin,off],(e [[]] rfl).1⟩
  refine ⟨⟨base.host,⟨f,(e [[]] rfl).1,?_⟩,?_,p⟩,⟨(e [[]] rfl).2,j⟩⟩
  · intro i k;change mark (priceRow 0 []) = _ at k;rw [off] at k;contradiction
  cases a with | node y _ => exact y

theorem Blocks.slot (h : Blocks x n k R) (e : R = P ++ a::T) :
    ∃ i, i < k ∧ ((P.length = 2*i ∧ a = [(x+2*i,forest [bar (x+2*i+1) 1])] ∧
      ∃ U, T = bar (x+2*i) (n+i+3) :: U ∧ Blocks (x+2*i+2) (n+i+1) (k-(i+1)) U) ∨
      (P.length = 2*i+1 ∧ a = bar (x+2*i) (n+i+3) ∧ Blocks (x+2*i+2) (n+i+1) (k-(i+1)) T)) := by
  induction k generalizing x n R P with
  | zero => rw [blocks_zero.mp h] at e;simp at e
  | succ k ih =>
    obtain ⟨U,rfl,u⟩ := blocks_step.mp h
    cases P with
    | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨0,by omega,.inl ⟨rfl,rfl,_,rfl,u⟩⟩
    | cons c P =>
      replace e := (List.cons.inj e).2
      cases P with
      | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨0,by omega,.inr ⟨rfl,rfl,u⟩⟩
      | cons b P =>
        obtain ⟨i,l,t⟩ := ih u (List.cons.inj e).2
        refine ⟨i+1,by omega,?_⟩
        rw [show x+2*(i+1)=x+2+2*i by omega,show n+(i+1)=n+1+i by omega,
          show k+1-(i+1+1)=k-(i+1) by omega,List.length_cons,List.length_cons]
        exact t.imp (fun h => ⟨by have := h.1;omega,h.2⟩) (fun h => ⟨by have := h.1;omega,h.2⟩)

theorem Blocks.parents (h : Blocks x n k R) (e : R = P ++ a::T) (v : paysFirst a p) :
    x ≤ p ∧ (p = x + P.length ∨ p+1 = x + P.length) := by
  obtain ⟨i,_,⟨l,rfl,_⟩|⟨l,rfl,_⟩⟩ := h.slot e <;> have y : x+2*i = p := Option.some.inj v <;> omega
end R5Z.HistEntry
