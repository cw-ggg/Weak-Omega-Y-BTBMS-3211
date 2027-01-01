import R5ZFrontEqualFeeLog
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}

/-- 叶只有一件早名，尾段空。无论实父行怎样，门不可能强制。 -/
theorem optional {v : Bool} (len : A.length = x+1) (f : Flag A (leaf x) v) : v = false := by
  obtain ⟨_,e⟩ := f
  dsimp only [leaf,List.head?_cons,Option.map_some,Option.getD_some] at e
  have er : Early x [relKey (x+1) (forest [bar (x+1) 1])] := by
    intro a m
    rw [List.mem_singleton.mp m]
    exact ⟨forest [bar x 1],by simp [relKey,bar,Tree.empty,Tree.map,Tree.mapCols,Tree.mapCol]⟩
  rw [len,priceRow,List.map_cons,List.map_nil,lowGate] at e
  split at e
  · contradiction
  change lowDecision _ x [relKey (x+1) (forest [bar (x+1) 1])] false = some v at e
  rw [lowDecision,drop_early er le_rfl] at e
  dsimp only at e
  repeat' first | exact (Option.some.inj e).symm | contradiction | split at e

theorem leaf_step (len : A.length = x+1) (n : ℕ) (R : Stack) :
    PutLow A (leaf x) (bar x (n+3)::R) (bar x (n+3)::R) ∧
    ReadLow A (leaf x) (bar x (n+3)::R) (bar x (n+3)::R) := by
  by_cases gate : ∃ v, Flag A (leaf x) v
  case neg => exact ⟨.inl ⟨gate,rfl⟩,.inl ⟨gate,rfl⟩⟩
  obtain ⟨v,f⟩ := gate
  obtain rfl := optional len f
  refine ⟨.inr ⟨_,f,?_⟩,.inr ⟨_,f,?_⟩⟩
  · have no : test (x+1) one (x+1+1) (bar x (n+3)) = false := by
      rw [←Bool.not_eq_true,test_spec,TestHigh]
      have c : charge (x+1) (priceRow (x+1+1) (bar x (n+3))) = [] := by
        rw [charge,bar,List.replicate_succ,priceRow,List.map_cons,List.takeWhile_cons,
          if_neg (by simp)];rfl
      rw [c,show R5Z.PhysBT.parent (priceRow (x+1+1) (bar x (n+3))) 0 = some x from rfl]
      simp
    delta Wrap
    simp [len,top,spanHigh,no]
  delta Unwrap
  rw [len,List.head?_cons,if_neg]
  · exact ⟨rfl,rfl⟩
  rw [low_shift];intro e
  exact (Nat.succ_ne_self x) (congrArg Prod.fst (List.cons.inj (Option.some.inj e)).1).symm

/-- 裸列没有低门，所有实附件均为空。 -/
theorem bare_step (empty : ∀ e ∈ b, e.2 = Tree.empty)
    (tail : LowPost (A ++ [b]) R R ∧ LowPre (A ++ [b]) R R) :
    LowPost A (b::R) (b::R) ∧ LowPre A (b::R) (b::R) := by
  have off : ¬ ∃ v, Flag A b v := by
    rintro ⟨_,_,e⟩
    cases b with
    | nil => contradiction
    | cons a b =>
      obtain ⟨p,H⟩ := a
      obtain rfl : H = Tree.empty := empty _ List.mem_cons_self
      contradiction
  constructor
  · refine .cons rfl ?_ tail.1 (.inl ⟨off,rfl⟩)
    intro i p H K a c
    obtain rfl := (Prod.mk.inj (Option.some.inj (a.symm.trans c))).2
    obtain rfl : H = Tree.empty := empty _ (List.mem_of_getElem? a)
    exact .nil
  refine .cons (.inl ⟨off,rfl⟩) rfl ?_ tail.2
  intro i p H K a c
  obtain rfl := (Prod.mk.inj (Option.some.inj (c.symm.trans a))).2
  obtain rfl : H = Tree.empty := empty _ (List.mem_of_getElem? c)
  exact .nil

theorem low (h : Blocks x n k R) (len : A.length = x+1) :
    LowPost A R R ∧ LowPre A R R := by
  induction k generalizing A x n R with
  | zero => rw [blocks_zero.mp h];exact ⟨.nil,.nil⟩
  | succ k ih =>
    obtain ⟨U,rfl,b⟩ := blocks_step.mp h
    have r := ih (A:=A ++ [leaf x] ++ [bar x (n+3)]) b (by simp [len])
    have t := bare_step (A:=A ++ [leaf x]) (b:=bar x (n+3))
      (fun _ m => congrArg Prod.snd (List.mem_replicate.mp m).2) r
    have f := leaf_step len n U
    have slot : ∀ (i p : ℕ) (H K : Forest), (leaf x)[i]? = some (p,H) → (leaf x)[i]? = some (p,K) →
        LowPost (A ++ [leaf x]) H.cols K.cols ∧ LowPre (A ++ [leaf x]) H.cols K.cols := by
      intro i p H K e y
      obtain rfl := (Prod.mk.inj (Option.some.inj (e.symm.trans y))).2
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? e))).2
      exact bare_both _ (by simp [bar])
    exact ⟨.cons rfl (fun i p H K e y => (slot i p H K e y).1) t.1 f.1,
      .cons f.2 rfl (fun i p H K e y => (slot i p K H e y).2) t.2⟩

end R5ZFrontEqualFee.History
