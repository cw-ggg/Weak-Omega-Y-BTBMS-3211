import R5ZHistEntryOrder
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem blockPass (g : Port) (gx : g.x = 0) (key : g.s = fee (k+3)) (n : ℕ) :
    (Protect.line g g.start (protect g n g.start.inner)).cut (tokens ([(0,forest [bar 1 1])])) = none := by
  have upper : g.upper = Tree.empty := (List.append_singleton_inj.mp
    (show g.front ++ [g.upper] = fee (k+2) ++ [Tree.empty] from key.trans List.replicate_succ')).2
  have quiet : Silent g.start.inner (gwordAt 0 (forest [bar 1 1])) := by
    intro a m p e
    change a ∈ [_] at m
    obtain rfl := List.mem_singleton.mp m
    have eq : 1 = p := WithBot.coe_injective e
    rw [← eq,Scope.inner,Port.start,gx];rfl
  have z := shield n (Scope.deeper g.first) quiet
  have y : (payment g g.start (protect g n g.start.inner) []).cut (toLex (0,forest [bar 1 1])) = none := by
    change ((Protect.inside g g.start _ [] 0).cut (forest [bar 1 1])).map _ = none
    rw [Protect.paid n g.first,if_neg _,z]
    · rfl
    intro yes
    have l := (Guard.Gate.at_slot.mp yes).2.2.2
    change relKey g.start.z (forest [bar 1 1]) ≤ g.upper at l
    rw [upper] at l
    exact l.not_gt ((relKey_lt_iff _ Tree.empty _).mpr (Forest.empty_lt (by simp [forest,Tree.empty])))
  change Guard.Pass.scan _ [] [toLex (0,forest [bar 1 1])] = none
  rw [Guard.Pass.no y];rfl

theorem blockBeta (g : Port) (gx : g.x = 0) (key : g.s = fee (k+3)) : beta g (forest ([(0,forest [bar 1 1])] :: bar 0 (k+1+3) :: R)) = forest [[(0,forest [bar 1 1])]] := by
  have yes : ahead g g.start (tokens ([(0,forest [bar 1 1])])) := by
    rw [ahead,receipt,gx,key]
    exact Protect.Later.left (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Forest.empty_lt (by simp [forest,Tree.empty])⟩) :
      toLex (0,(Tree.empty : Forest)) < toLex (0,forest [bar 1 1])) _ _
  have no : ¬ ahead g (advance g g.start (tokens ([(0,forest [bar 1 1])]))) (tokens (bar 0 (k+1+3))) := by
    intro h
    apply h.2
    rw [receipt,gx,key]
    have eq (z : ℕ) : rebuild z (bill 0 (fee (k+3))) = bar 0 (k+3) := by
      simp only [rebuild,bill,fee,bar,List.map_replicate];rfl
    rw [eq,show k+1+3=k+3+1 by omega,show bar 0 (k+3+1) = bar 0 (k+3) ++ [(0,Tree.empty)] from List.replicate_succ',tokens_append]
    exact List.prefix_append _ _
  rw [beta,clipped]
  change decodeRows (Guard.finish _ (trim g g.start (tokens ([(0,forest [bar 1 1])]) :: tokens (bar 0 (k+1+3)) :: board R))) = _
  rw [trim_cons,if_pos yes,trim_cons,if_neg no]
  generalize sizeOf (forest ([(0,forest [bar 1 1])] :: bar 0 (k+1+3) :: R)) = n
  change decodeRows (Guard.finish (Series.run (fun v => Protect.line g v (protect g n v.inner))
    (advance g) g.start) _) = _
  rw [Series.skip (fun v => Protect.line g v (protect g n v.inner)) (advance g) (z := g.start) (blockPass g gx key n)]
  rfl

theorem Blocks.beta (u : Blocks x (n+1) (k+1) R) (j : Port) (a : j.x = x) (b : j.s = fee (n+3)) :
    Protect.beta j (forest R) = forest [[(x,forest [bar (x+1) 1])]] := by
  obtain ⟨U,h⟩ := existsBlocks 0 (n+1) (k+1)
  have y := h.lift (w := 0) (d := x) (by rw [Nat.zero_add];exact u) le_rfl
  obtain ⟨g,gx,key⟩ := port_exists (key_fee 0 n)
  rw [← y,betaShift (Nat.zero_le _) (by rw [gx,Nat.zero_add];exact a) (b.trans key.symm)
    (by rw [key];exact early_fee _ _)]
  obtain ⟨_,rfl,_⟩ := blocks_step.mp h
  rw [blockBeta g gx key,Phys.shift_cols,List.map_singleton,movedLeaf le_rfl,Nat.zero_add]

theorem leafFixed (len : A.length=x+1) (j : Port) (a : j.x = x) (b : j.s = fee (n+3)) :
    Protected j A (forest [[(x,forest [bar (x+1) 1])]]) (forest [[(x,forest [bar (x+1) 1])]]) := by
  obtain ⟨R,h⟩ := existsBlocks x (n+1) 1
  have f := beta_fixed j (forest R)
  rw [h.beta j a b] at f
  unfold Protected;rw [f]
  exact sealed_close (sealRich x len (seal_empty _)) (fit_cons.mpr ⟨richLine x,fit_empty _⟩).1
end R5Z.HistEntry
