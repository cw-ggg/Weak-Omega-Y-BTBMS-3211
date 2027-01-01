import R5ZSelfPassBTUndo
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

abbrev LowBoth (A R T : Stack) := LowPost A R T ∧ LowPre A T R
abbrev GuardBoth (A R T : Stack) := Post PutGuard A R T ∧ Pre ReadGuard A T R
abbrev NoFlag (A : Stack) (b : Column) := ¬∃ v, Flag A b v
abbrev QuietSlots (A : Stack) (b : Column) :=
  ∀ e ∈ b, LowBoth (A ++ [b]) e.2.cols e.2.cols ∧ GuardBoth (A ++ [b]) e.2.cols e.2.cols

theorem low_cons {A R S T : Stack} {b : Column}
    (slots : ∀ e ∈ b, LowBoth (A ++ [b]) e.2.cols e.2.cols)
    (tail : LowBoth (A ++ [b]) R S) (here : PutLow A b S T ∧ ReadLow A b T S) :
    LowBoth A (b::R) (b::T) := by
  refine ⟨.cons rfl ?_ tail.1 here.1,.cons here.2 rfl ?_ tail.2⟩
  · intro i p F G a g
    obtain rfl := (Prod.mk.inj (Option.some.inj (a.symm.trans g))).2
    exact (slots (p,F) (List.mem_of_getElem? a)).1
  intro i p F G a g
  obtain rfl := (Prod.mk.inj (Option.some.inj (g.symm.trans a))).2
  exact (slots (p,F) (List.mem_of_getElem? a)).2

theorem guard_cons {A R S T : Stack} {b : Column}
    (slots : ∀ e ∈ b, GuardBoth (A ++ [b]) e.2.cols e.2.cols)
    (tail : GuardBoth (A ++ [b]) R S) (here : PutGuard A b S T ∧ ReadGuard A b T S) :
    GuardBoth A (b::R) (b::T) :=
  ⟨.cons (fun _ m => (slots _ m).1) tail.1 here.1,.cons here.2 (fun _ m => (slots _ m).2) tail.2⟩

theorem low_off {A : Stack} {b : Column} (u : NoFlag A b) (S : Stack) :
    PutLow A b S S ∧ ReadLow A b S S := ⟨.inl ⟨u,rfl⟩,.inl ⟨u,rfl⟩⟩

theorem empty_slots (A : Stack) : LowBoth A [] [] ∧ GuardBoth A [] [] := ⟨⟨.nil,.nil⟩,⟨.nil,.nil⟩⟩

theorem bare_slots (A : Stack) (x : ℕ) (b : Column) (e : ∀ v ∈ b, v.2 = Tree.empty) :
    LowBoth A [(x,Tree.empty)::b] [(x,Tree.empty)::b] ∧
    GuardBoth A [(x,Tree.empty)::b] [(x,Tree.empty)::b] := by
  have no : NoFlag A ((x,Tree.empty)::b) := by
    rintro ⟨v,_,t⟩;contradiction
  have g : PutGuard A ((x,Tree.empty)::b) [] [] ∧ ReadGuard A ((x,Tree.empty)::b) [] [] := by
    by_cases p : Public (A ++ [(x,Tree.empty)::b]) A.length
    · exact unchanged p rfl (guard_end _ _)
    exact ⟨.inl ⟨p,rfl⟩,.inl ⟨p,rfl⟩⟩
  have sl : QuietSlots A ((x,Tree.empty)::b) := by
    intro v m;rcases List.mem_cons.mp m with rfl|m
    · exact empty_slots _
    rw [e _ m];exact empty_slots _
  exact ⟨low_cons (fun _ m => (sl _ m).1) ⟨.nil,.nil⟩ (low_off no _),
    guard_cons (fun _ m => (sl _ m).2) ⟨.nil,.nil⟩ g⟩

theorem pay_slots (A : Stack) (x : ℕ) : QuietSlots A (pay x) := by
  intro v m;rcases List.mem_cons.mp m with rfl|m
  · exact bare_slots _ (x+1) [(x+1,.empty)] (by simp)
  rcases List.mem_cons.mp m with rfl|m
  · exact bare_slots _ (x+1) [] (by simp)
  rw [List.mem_singleton.mp m];exact empty_slots _

theorem cap_slots (A : Stack) : QuietSlots A cap := by
  intro v m;rw [List.mem_singleton.mp m];exact bare_slots _ 1 [(1,.empty)] (by simp)

theorem pair_slots (A : Stack) : QuietSlots A pairRow :=
  by
    intro v m;rcases List.mem_cons.mp m with rfl|m
    · exact bare_slots _ 2 [(2,.empty)] (by simp)
    rw [List.mem_singleton.mp m];exact bare_slots _ 2 [] (by simp)

/-- 只有全部高孩子且无余林时，添裸与收裸在任意父栈上互逆。 -/
theorem add_bare {A P V : Stack} {b : Column} {f : Bool} (flag : Flag A b f)
    (high : top A.length one P = P) (ne : P ≠ [])
    (move : (shift A.length 1 (forest P)).cols = V)
    (after : top (A.length+1) one V = V) (body : (PhysBT.body (A.length+1) V).cols = V) :
    PutLow A b P (lowColumn A.length b :: V) ∧ ReadLow A b (lowColumn A.length b :: V) P := by
  have empty (i j : ℕ) : (shift i j Tree.empty).cols = [] := rfl
  have n : V ≠ [] := by rw [←move,PhysBT.shift_cols];exact fun e => ne (List.map_eq_nil_iff.mp e)
  refine ⟨.inr ⟨f,flag,?_⟩,.inr ⟨f,flag,?_⟩⟩
  · unfold Wrap;rw [high];dsimp only
    rw [if_neg (fun v => ne v.2)]
    refine ⟨Tree.empty,by rw [empty,List.append_nil],?_⟩
    rw [if_neg (by rintro ⟨_,_,h,_⟩;contradiction),move,empty,List.append_nil]
  unfold Unwrap
  rw [List.head?_cons,if_pos rfl,List.tail_cons,after];dsimp only
  rw [if_neg (fun v => n v.2)]
  exact ⟨P,Tree.empty,move,by rw [body,if_pos rfl,empty,List.append_nil],by rw [empty,List.append_nil]⟩

theorem low_flag : Flag [[],cap] pairRow false := ⟨.next (q:=1) (by decide) (by decide +kernel)
    (.next (q:=0) (by decide) (by decide +kernel) .stop),low_last 0 true⟩

theorem low_step : PutLow [[],cap] pairRow [pay 2] [transfer,pay 3] ∧
    ReadLow [[],cap] pairRow [transfer,pay 3] [pay 2] := by
  have t := add_bare (P:=[pay 2]) (V:=[pay 3]) low_flag (by decide +kernel) (by simp)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show lowColumn [[],cap].length pairRow = transfer by decide +kernel] at t
  exact t

theorem low_end : NoFlag [[],cap,pairRow] (pay 2) := by
  rintro ⟨v,h,g⟩
  cases v <;> revert g <;> decide +kernel

theorem low_both : LowBoth [] U.cols T.cols := by
  have root : NoFlag [] [] := by rintro ⟨v,_,g⟩;contradiction
  have off : NoFlag [[]] cap := by
    rintro ⟨v,_,g⟩
    change lowGate (priceRow 1 cap) (priceRow 0 []) = some v at g
    rw [cap,R5ZFullBTPair.low_first] at g;contradiction
  exact low_cons (by simp) (low_cons (fun _ m => (cap_slots _ _ m).1)
    (low_cons (fun _ m => (pair_slots _ _ m).1)
      (low_cons (fun _ m => (pay_slots _ 2 _ m).1) ⟨.nil,.nil⟩ (low_off low_end _)) low_step)
    (low_off off _)) (low_off root _)

theorem guard_both : GuardBoth [[]] upper.cols middle.cols := by
  have tail : GuardBoth [[],cap] [pay 1] [pay 1] :=
    guard_cons (fun _ m => (pay_slots _ 1 _ m).2) ⟨.nil,.nil⟩ (unchanged pub2 rfl (guard_end _ _))
  exact guard_cons (fun _ m => (cap_slots _ _ m).2) tail active_guard
end R5ZSelfPassBT
