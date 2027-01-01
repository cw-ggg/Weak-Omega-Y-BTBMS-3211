import R5ZFullBTPairTop
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullBTPair
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
open R5ZStableInflate (BTree BPacket RootTop)
open R5ZStableCrownBT

variable {s : List Key} {B : Stack} {c : Column} {F H : Forest} {k z : ℕ} {p : Bool}

theorem no_extra (k : ℕ) : (D k).cols[degree (D k)]? = none := by
  rw [d_deg];simp [D,pureFee,Tree.cols]

theorem first_fees (k : ℕ) : rowFees 1 (firstRow k) = [short k] := by
  rw [rowFees,first_key]
  change slotFees [(0,D k)] ((0,D k),0) ++ [] = _
  simp only [slotFees,no_extra,Option.any_none,Bool.false_eq_true,↓reduceIte,List.append_nil]
  exact congrArg (fun t => [t]) (nu_of_noninc (small_ok 0 k).1)

theorem both_fees (k : ℕ) (p : Bool) : rowFees 2 (row 1 k p) = [short k,full k p] := by
  rw [rowFees,row_key 1 k p]
  let r : Row Key := [(1,D k),(1,I p)]
  have non : (I p).cols[degree (I p)]?.any (fun t => decide (2 ≤ t.length)) = false := by cases p <;> rfl
  change slotFees r ((1,D k),0) ++ (slotFees r ((1,I p),1) ++ []) = _
  simp only [slotFees,no_extra,non,Option.any_none,Bool.false_eq_true,↓reduceIte,List.append_nil]
  change [nu (short k),nu (full k p)] = _
  rw [nu_of_noninc (small_ok 1 k).1,nu_of_noninc (sorted k p)]

/-- 递归 candidates 时，一个双裸或单裸数组的内部不报键。 -/
theorem inner_small {u : ℕ} (shape : ∀ a ∈ H.cols, a = bar u 2 ∨ a = bar u 1)
    (v : Place z H B c F) (m : s ∈ rowFees (z+B.length) c) : s ≤ two := by
  cases H with | node R =>
  rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,q,G,U,e,n,g,_⟩
  · rcases shape _ (by rw [Tree.cols,e];simp : c ∈ _) with rfl|rfl
    · change s ∈ [fee 1,two] at m
      rcases List.mem_cons.mp m with rfl|h
      · exact (gt 1).le
      exact (List.mem_singleton.mp h).le
    exact (List.mem_singleton.mp m).le.trans (gt 1).le
  have h : G = Tree.empty := by
    rcases shape _ (by rw [Tree.cols,e];simp : a ∈ _) with rfl|rfl <;>
      exact (Prod.mk.inj (List.mem_replicate.mp n).2).2
  subst G;exact (empty_no_place g).elim

def Small (H : Forest) := ∃ u, ∀ a ∈ H.cols, a = bar u 2 ∨ a = bar u 1

theorem pure_small (z k : ℕ) : Small (pureH z k) :=
  ⟨z,fun _ m => .inl (List.mem_replicate.mp m).2⟩

theorem tail_small (z : ℕ) (p : Bool) : Small (lastH z p) := by
  refine ⟨z,?_⟩;cases p
  · simp [lastH,Tree.empty,Tree.cols]
  exact fun _ m => .inr (List.mem_singleton.mp m)

theorem surface {R : Stack} (a : ∀ b ∈ R, ∀ e ∈ b, Small e.2)
    (v : Place z (forest R) B c F) (m : s ∈ rowFees (z+B.length) c) (h : two < s) :
    ∃ T, R = B ++ c::T := by
  rcases v.cases' with ⟨T,e,_⟩|⟨P,b,T,q,G,U,e,n,g,rfl⟩
  · exact ⟨_,e⟩
  obtain ⟨_,shape⟩ := a b (by rw [e];simp) (q,G) n
  rw [List.length_append,List.length_append,List.length_singleton,←Nat.add_assoc,←Nat.add_assoc] at m
  exact (h.not_ge (inner_small shape g m)).elim

theorem row_small (k : ℕ) (p : Bool) : ∀ e ∈ row 1 k p, Small e.2 := by
  intro e m;rcases List.mem_cons.mp m with rfl|m
  · exact pure_small _ _
  rw [List.mem_singleton.mp m];exact tail_small _ _

theorem exactly (x k : ℕ) (p : Bool) (L : Stack) (len : x+L.length = 1)
    (start : ((L ++ [row 1 k p]).head?.bind (fun a => PhysBT.parent (priceRow (x+1) a) 0)) = some x)
    (small : ∀ b ∈ L, ∀ e ∈ b, Small e.2)
    (pref : ∀ B c T, L ++ [row 1 k p] = B ++ c::T → rowFees (x+1+B.length) c ⊆ [short k,full k p]) :
    menu x (forest (L ++ [row 1 k p])) = [short k,full k p] := by
  apply List.Pairwise.eq_of_mem_iff (menu_order _ _) (by simp)
  intro s
  rw [menu,Tree.cols,if_pos start,candidate_iff]
  constructor
  · rintro ⟨⟨B,c,F,v,m⟩,h,_⟩
    obtain ⟨T,e⟩ := surface (by
      intro b a;rcases List.mem_append.mp a with a|a
      · exact small b a
      rw [List.mem_singleton.mp a];exact row_small _ _) v m h
    exact pref B c T e m
  intro m
  refine ⟨⟨_,_,_,here (x+1) L (row 1 k p) [],?_⟩,?_⟩
  · rw [show x+1+L.length = 2 by omega,both_fees];exact m
  rcases List.mem_cons.mp m with rfl|m
  · exact (small_ok x k).2
  rw [List.mem_singleton.mp m];exact (big_ok x k p).2

theorem root_menu (k : ℕ) (p : Bool) : menu 0 (forest [firstRow k,row 1 k p]) = [short k,full k p] := by
  refine exactly 0 k p [firstRow k] rfl rfl ?_ ?_
  · intro b h e m;rw [List.mem_singleton.mp h] at m
    rw [List.mem_singleton.mp m];exact pure_small _ _
  rintro (_|⟨b,(_|⟨a,B⟩)⟩) c T h
  · obtain ⟨rfl,_⟩ := List.cons.inj h;simp [first_fees]
  · obtain ⟨rfl,_⟩ := List.cons.inj (List.cons.inj h).2;simp [both_fees]
  simp at h

theorem inner_menu (k : ℕ) (p : Bool) : menu 1 (forest [row 1 k p]) = [short k,full k p] := by
  refine exactly 1 k p [] rfl rfl (by simp) ?_
  rintro (_|⟨b,B⟩) c T h
  · obtain ⟨rfl,_⟩ := List.cons.inj h;simp [both_fees]
  simp at h
end R5ZFullBTPair
