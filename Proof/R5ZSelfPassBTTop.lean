import R5ZSelfPassBTNative
import R5ZStableProtectBTThree
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair
open R5ZStableInflate (RootTop)

abbrev cap := firstRow 0
abbrev due2 := R5ZFullBTPair.full 0 true
abbrev due3 := due2 ++ [Tree.empty]
abbrev pairRow := R5ZFullBTPair.row 1 0 true
abbrev old := forest [pay 1]
abbrev movedBody := forest [pay 2]
abbrev splitBody := forest [pairRow,pay 2]
abbrev upper := forest [cap,pay 1]
abbrev middle := forest [cap,pairRow,pay 2]

/-- 末槽为裸，所在实列累计超界时，任意附高和任意前列都不发生末降。 -/
theorem no_drop {x z : ℕ} {s : List Key} {P : Stack} {l : Column} {p : ℕ}
    (high : s < amount (priceRow (z+P.length) (l ++ [(p,Tree.empty)]))) :
    Drops x s z (lastBit P l p Tree.empty) (lastBit P l p Tree.empty) := by
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,t⟩
  generalize e : lastBit P l p Tree.empty = F at t
  cases t with
  | bare h =>
    obtain ⟨rfl,rfl,rfl,_⟩ := Protect.bit_same e
    exact high.not_ge h
  | inner k =>
    obtain ⟨_,_,_,eq⟩ := Protect.bit_same e
    rw [←eq] at k
    generalize a : (Tree.empty : Forest) = D at k
    cases k <;> simp [lastBit,Tree.empty] at a

theorem highest : RootTop B₀ B₁ := by
  have q : shift 0 1 (forest [pay 0]) = old := by decide +kernel
  have t : Drops 0 (short 0) 2 (shift 0 1 (forest [pay 0])) old := by
    rw [q];exact no_drop (P:=[]) (l:=pairRow) (p:=1) (by decide +kernel)
  exact (R5ZStableInflate.Pure.undo_full (P:=[pay 0]) (R:=[pay 1])
    (by decide +kernel) (by decide +kernel) (by simp) (R5ZFullBTPair.lead 0) t
    (again 0 _) (by decide +kernel) (by decide +kernel)).1

theorem highest_back : UndoRoot B₁ B₀ ∧ Fit 1 upper := by
  have t := highest
  rw [← decoded] at t ⊢
  exact root_back real stable_head finite t

theorem fit_old : Fit 2 old := (fit_cons.mp highest_back.2).2

theorem top_end (A : Stack) (b : Column) (quiet : mark (priceRow A.length b) = none)
    (e : ∀ v ∈ b, v.2 = Tree.empty) : TopRest A [b] := by
  refine .cons (fun _ => ⟨quiet,?_⟩) (fun v m => by rw [e _ m];exact .nil) .nil
  simp [pureTop,quiet,Tree.cols]

theorem top_rest : TopRest [[]] upper.cols := by
  refine .cons (fun _ => ⟨by decide +kernel,by decide +kernel⟩) ?_
    (.cons (fun _ => ⟨by decide +kernel,by decide +kernel⟩) ?_ .nil)
  · intro v m;rw [List.mem_singleton.mp m]
    exact top_end _ [(1,.empty),(1,.empty)] (by decide +kernel) (by simp)
  intro v m
  rcases List.mem_cons.mp m with rfl|m
  · exact top_end _ [(2,.empty),(2,.empty)] (by decide +kernel) (by simp)
  rcases List.mem_cons.mp m with rfl|m
  · exact top_end _ [(2,.empty)] (by decide +kernel) (by simp)
  rw [List.mem_singleton.mp m];exact .nil
end R5ZSelfPassBT
