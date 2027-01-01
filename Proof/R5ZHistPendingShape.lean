import R5ZHistPendingRich
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem richLine (x : ℕ) : Line (x+1) ([(x,forest [bar (x+1) 1])]) := by
  refine ⟨by simp,by simp [Earlier],List.pairwise_singleton _ _,?_⟩
  intro v m;rw [List.mem_singleton.mp m];exact fit_cons.mpr ⟨Bare.line _ 0,fit_empty _⟩

theorem richTicket (x : ℕ) : Ticket [] (x+1) ([(x,forest [bar (x+1) 1])]) := by
  refine ⟨by simp,?_⟩
  intro v m;rw [List.mem_singleton.mp m]
  apply paid_cons.mpr
  refine ⟨⟨?_,?_⟩,paid_empty _ _⟩
  · intro q _ i h
    obtain ⟨v,e,_⟩ := Option.map_eq_some_iff.mp h
    have l := (List.getElem?_eq_some_iff.mp e).1
    change i < 1 at l
    obtain rfl : i=0 := by omega
    exact (Bare.gt 1).le
  intro u n;rw [(List.mem_replicate.mp n).2];exact paid_empty _ _

theorem richInside (x : ℕ) : HistLocal.Inside (x+1) ([(x,forest [bar (x+1) 1])]) := by
  intro v m;rw [List.mem_singleton.mp m]
  refine ⟨⟨?_,?_⟩,nested_cons.mpr ⟨inside_bar _ _ _,nested_empty _⟩⟩
  · intro c k;rw [List.mem_singleton.mp k];simp [bar,PhysBT.below]
  intro _ e k q z
  change e ∈ [_] at k
  obtain rfl := List.mem_singleton.mp k
  exact (WithBot.coe_injective z : x+1=q).le

theorem sealRich (x : ℕ) (e : A.length = x+1) (h : Sealed (A ++ [[(x,forest [bar (x+1) 1])]]) (forest T)) :
    Sealed A (forest ([(x,forest [bar (x+1) 1])] :: T)) := by
  apply seal_cons.mpr
  refine ⟨?_,?_,h⟩
  · intro v m;rw [List.mem_singleton.mp m];exact seal_bar _ _ _ _ (unmarked _ _ _) (seal_empty _)
  intro a _ step
  rw [e] at step
  have off : mark (priceRow (x+1) ([(x,forest [bar (x+1) 1])])) = none := by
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
  rw [nextMin,off] at step;contradiction

theorem barLine (h : x < z) (n : ℕ) : Line z (bar x (n+1)) := by
  refine ⟨by simp [bar],?_,?_,?_⟩
  · intro v m;rw [(List.mem_replicate.mp m).2];exact h
  · simp only [bar,priceRow,tokens,List.map_replicate,Noninc,List.pairwise_replicate];exact .inr le_rfl
  intro v m;rw [(List.mem_replicate.mp m).2];exact fit_empty _

theorem richStart : Start [] [] (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) := by
  have se : Sealed [[]] (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) := sealRich 0 rfl (seal_bar _ _ _ _ (unmarked _ _ _)
    (sealRich 2 rfl (seal_bar _ _ _ _ (unmarked _ _ _) (seal_empty _))))
  have se' : Sealed [] (forest ([]::(forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]).cols)) := seal_cons.mpr ⟨by simp [Slots],by intro a _ m;contradiction,se⟩
  refine ⟨base.host,⟨?_,se,by intro _ m;contradiction⟩,?_,?_⟩
  · exact fit_cons.mpr ⟨richLine 0,fit_cons.mpr ⟨barLine (by decide : 0<2) 2,
      fit_cons.mpr ⟨richLine 2,fit_cons.mpr ⟨barLine (by decide : 2<4) 3,fit_empty _⟩⟩⟩⟩
  · cases se' with | node l _ => exact l
  exact paid_cons.mpr ⟨richTicket 0,paid_cons.mpr ⟨ticket _ _ _,paid_cons.mpr ⟨richTicket 2,
    paid_cons.mpr ⟨ticket _ _ _,paid_empty _ _⟩⟩⟩⟩
end R5Z.HistPending
