import R5ZStableLineBTPrice
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableLineBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT
open R5TriProbe (L)

variable {s : List Key} {B : Stack} {c : Column} {F : Forest} {k : ℕ}

theorem prices (k : ℕ) : rowFees 1 (cell k) = [billOf k] := by
  change (slotFees [(0,cost k)] ((0,cost k),0) ++ []) = _
  rw [List.append_nil]
  change (if (cost k).cols[degree (cost k)]?.any (fun t => decide (2 ≤ t.length)) then
    [billOf k,nu ((billOf k).dropLast ++ [pureFee (degree (cost k)+1)])] else [billOf k]) = _
  rw [deg,cost,relative,Tree.cols,List.getElem?_append_right (by simp),List.length_replicate,
    Nat.sub_self];rfl

theorem inner_small {z : ℕ} (v : Place z (height 1 k) B c F)
    (u : s ∈ rowFees (z+B.length) c) : s ≤ two := by
  rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,p,H,U,e,m,g,_⟩
  · have m : c ∈ (height 1 k).cols := by rw [height,Tree.cols,e];simp
    rcases List.mem_append.mp m with m|m
    · rw [(List.mem_replicate.mp m).2] at u
      change s ∈ [fee 1,two] at u
      rcases List.mem_cons.mp u with rfl|h
      · exact (gt 1).le
      exact (List.mem_singleton.mp h).le
    rw [List.mem_singleton.mp m] at u
    exact (List.mem_singleton.mp u).le.trans (gt 1).le
  have y : a ∈ (height 1 k).cols := by rw [height,Tree.cols,e];simp
  have r : H = Tree.empty := by
    rcases List.mem_append.mp y with y|y
    · rw [(List.mem_replicate.mp y).2] at m;simp at m;exact m.2
    rw [List.mem_singleton.mp y] at m;exact (Prod.mk.inj (List.mem_singleton.mp m)).2
  subst H;exact (empty_no_place g).elim

theorem menu_eq (k : ℕ) : menu 0 (forest [cell k]) = [billOf k] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (List.pairwise_singleton _ _)
  intro t
  rw [menu,if_pos (by rfl),candidate_iff,List.mem_singleton]
  constructor
  · rintro ⟨⟨P,a,H,v,u⟩,big,_⟩
    rcases v.cases' with ⟨T,e,_⟩|⟨Q,b,T,p,G,U,e,m,g,rfl⟩
    · cases P with
      | cons => simp at e
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj e
        change t ∈ rowFees 1 (cell k) at u
        rw [prices] at u;exact List.mem_singleton.mp u
    cases Q with
    | cons => simp at e
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      rw [List.nil_append,List.length_append,List.length_singleton,← Nat.add_assoc] at u
      exact (big.not_ge (inner_small g u)).elim
  rintro rfl
  exact ⟨⟨[],_,_,here 1 [] (cell k) [],by rw [List.length_nil,Nat.add_zero,prices];simp⟩,(key k).2⟩

theorem allowed (k : ℕ) : Allowed 0 [] (forest [cell k]) (billOf k) := by
  constructor
  · rw [port,if_neg (by simp [hit,priceRow,cutQuery,keys,billOf,nu])];simp [BT.g,rest,priceRow]
  intro _;rw [gate];simp

theorem no_high (k : ℕ) : top 0 (billOf k) [cell k] = [] := by
  have off : test 0 (billOf k) 1 (cell k) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh]
    change ¬ ((∃ p, some 0 = some p ∧ 0 < p) ∨ billOf k < billOf k)
    simp
  simp [top,spanHigh,off]

theorem draw (k : ℕ) : Draw 0 [] (billOf k) (forest [cell k]) [] [] Tree.empty := by
  have e : History.crown 0 [] (billOf k) [] = cell k := by
    apply (price_eq 1 _ _).mp
    exact congrArg tokens (root_price (key k) [])
  exact ⟨allowed k,(no_high k).symm,by rw [bottom,Tree.cols,no_high,e];rfl,rfl⟩

theorem root_guard (k : ℕ) : GuardSkip [] [] (forest [cell k]) := by
  intro t m
  rw [List.length_nil,menu_eq] at m
  rw [List.mem_singleton.mp m]
  refine ⟨fun _ => no_high k,.flat (G:=Tree.empty) (draw k) ?_ le_rfl⟩
  change Closes _ (project 0 (shift 0 1 Tree.empty)) Tree.empty
  rw [project_shift];exact .empty

theorem descend (k : ℕ) : Descend (forest [cell k]) (menu 0 (forest [cell k])) (forest [cell k]) := by
  obtain ⟨g,x,s⟩ := HistStart.port_exists (key k)
  rw [menu_eq]
  refine .step .nil (.keep (allowed k) x s ?_)
  rw [Tree.cols,no_high];exact empty_fixed _ _

end R5ZStableLineBT
