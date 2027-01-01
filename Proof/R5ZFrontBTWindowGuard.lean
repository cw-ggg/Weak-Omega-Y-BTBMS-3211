import R5ZFrontBTWindow
import R5ZStableProtectBT

/-! 保护逆遍的局部读入。只查末次实写所读段的第一槽，空日志查原件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5ZStableProtectBT
open R5ZFrontBTGate (Shape Provisional Window)
open R5ZStableBT (decodeHead)
open R5ZStableInflate (RootTop)
variable {D E F G J K V H : Forest} {x n : ℕ} {a b : Column} {L : List Patch}

abbrev ceiling (x n : ℕ) : Column := [(x,height (x+1) n)]

def entry (x : ℕ) (D : Forest) : Bool :=
  freshTest (x+1) (priceRow (x+1) (D.cols.head?.getD []))

theorem pure_slots (A : Stack) (x n : ℕ) : Slots A (ceiling x n) := by
  intro e m;obtain rfl := List.mem_singleton.mp m
  change Sealed _ (height (x+1) n)
  refine .node ?_ ?_
  · intro P a R d t _ j
    have k : a ∈ List.replicate n (R5ZRaisedBT.twice (x+1)) := by rw [t];simp
    obtain rfl := (List.mem_replicate.mp k).2
    rw [show R5ZRaisedBT.twice (x+1) = pair (x+1) (x+1) from rfl,pair_none] at j
    contradiction
  intro P a R t y g
  have k : a ∈ List.replicate n (R5ZRaisedBT.twice (x+1)) := by rw [t];simp
  obtain rfl := (List.mem_replicate.mp k).2
  simp [R5ZRaisedBT.twice] at g;subst y;exact seal_empty _

theorem move_ceiling (x n : ℕ) : PhysBT.move 0 1 (ceiling x n) = ceiling (x+1) n := by
  simp only [PhysBT.move,mapCol_eq_map,List.map_cons,List.map_nil,Tree.map,treeMapCols_eq_map,
    List.map_replicate,shiftVal,Nat.zero_le,ite_true]
  rfl

theorem entry_bound (f : Fit (x+1) D) (e : entry x D = true) :
    ∃ n, ∀ a, D.cols.head? = some a → single a ≤ single (ceiling x n) := by
  cases g : D.cols.head? with
  | none => exact ⟨0,fun _ h => by contradiction⟩
  | some a =>
    obtain ⟨T,rfl⟩ := first_of g
    have ear := (fit_cons.mp f).1.ear
    cases a with
    | nil => exact ⟨0,fun _ h => by cases h;exact le_of_lt (by rfl)⟩
    | cons v a =>
      obtain ⟨p,F⟩ := v
      have l : p < x+1 := ear _ (.head _)
      change decide (p+1 = x+1 → relKey (x+1) F < pureFee ((relKey (x+1) F).cols.length+1)) = true at e
      refine ⟨(relKey (x+1) F).cols.length+1,?_⟩
      intro b h;obtain rfl := Option.some.inj h
      apply le_of_lt
      apply (single_price (x+1) _ _).mpr
      apply List.Lex.rel
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|k
      · apply Prod.Lex.lt_iff.mpr;right;refine ⟨rfl,?_⟩
        change relKey _ F < relKey _ (height _ _)
        rw [relative];exact of_decide_eq_true e rfl
      exact Prod.Lex.lt_iff.mpr (.inl k)

theorem entry_of_bound (k : ∀ a, D.cols.head? = some a → single a ≤ single (ceiling x n)) :
    entry x D = true := by
  unfold entry
  cases e : D.cols.head? with
  | none => rfl
  | some a =>
    have h := (price_le (x+1) _ _).mp (k a e)
    cases a with
    | nil => rfl
    | cons v a =>
      obtain ⟨p,F⟩ := v
      change decide (p+1 = x+1 → relKey (x+1) F < pureFee ((relKey (x+1) F).cols.length+1)) = true
      apply decide_eq_true;intro eq;obtain rfl := Nat.succ.inj eq
      change toLex (p,relKey (p+1) F) :: _ ≤ [toLex (p,relKey (p+1) (height (p+1) n))] at h
      rw [relative] at h
      have l : relKey (p+1) F ≤ pureFee n := by
        apply le_of_not_gt;intro gt
        exact h.not_gt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,gt⟩)))
      exact shorten_pure (l.trans_lt (pure_mono (Nat.lt_succ_self _)))

theorem project_entry (f : Fit 2 V) (c : Closes [[]] (project 0 V) G) (h : entry 1 V = true) :
    entry 0 G = true := by
  obtain ⟨n,b⟩ := entry_bound f h
  apply entry_of_bound (n:=n)
  intro a t
  exact project_first f.1 c (pure_slots _ _ _) (fun d g => by rw [move_ceiling];exact b _ g) t

theorem project_iff (f : Fit 2 V) (g : Fit 1 G) (c : Closes [[]] (project 0 V) G) :
    entry 0 G = true ↔ entry 1 V = true := by
  refine ⟨?_,project_entry f c⟩
  intro h
  obtain ⟨n,b⟩ := entry_bound g h
  have l : V ≤ shift 0 1 G := (project_le _ _ _).mp c.ext
  apply entry_of_bound (n:=n)
  intro a e
  obtain ⟨d,r,k⟩ := first_le l e
  rw [PhysBT.shift_cols,List.head?_map] at r
  obtain ⟨u,m,rfl⟩ := Option.map_eq_some_iff.mp r
  rw [← move_ceiling 0 n]
  exact k.trans ((single_moved _ _ _ _).mpr (b _ m))

def readTest (D : Forest) (L : List Patch) :=
  match L.getLast? with
  | none => entry 0 D
  | some t => entry 1 t.read

theorem trace_iff (tr : Trace [] [] D L) :
    entry 0 (finalBody 0 D L) = true ↔ readTest D L = true := by
  cases m : L.getLast? with
  | none => obtain rfl := List.getLast?_eq_none_iff.mp m;rfl
  | some t =>
    obtain ⟨w,o,f,_⟩ := tr.each t (List.mem_of_getLast? m)
    have e : finalBody 0 D L = t.result 0 := by
      obtain ⟨P,rfl⟩ := List.getLast?_eq_some_iff.mp m
      rw [finalBody,List.foldl_append];rfl
    rw [readTest,m,e]
    have first : (t.result 0).cols.head? = t.new.cols.head? := List.head?_append_of_ne_nil _ w.present
    rw [entry,first]
    exact project_iff (w.read.fit o.fit) f w.close

theorem pre_iff (p : Pre ReadGuard [[]] J.cols K.cols) : entry 0 K = true ↔ entry 0 J = true := by
  have e : J.cols.head? = K.cols.head? := by
    generalize J.cols = R at *;generalize K.cols = T at *
    cases p <;> rfl
  rw [entry,← e];rfl

abbrev gate (H : Forest) := pureTop 0 [] (forest (decodeHead H).cols.tail)

theorem gate_window (s : Provisional H) (g : gate H ≠ none) : Window H := by
  obtain ⟨F,U,R,e⟩ := first_slot s.toShape
  rw [window_iff s.toShape,first_test e]
  by_cases y : F = Tree.empty
  · subst F;exact ⟨1,by rfl⟩
  have a := sorted_row s.legal.2.2.1 (R5ZFan.outer 1)
  rw [e] at a
  change Noninc (tokens (priceRow 1 ((0,F)::U))) at a
  rw [gate,e,Tree.cols,List.tail_cons,R5ZStableInflate.pure_first a y] at g
  split at g
  · rename_i yes
    have eq := (of_decide_eq_true (show decide _ = true from yes)).2
    exact ⟨degree (relKey 1 F)+1,eq.trans_lt (pure_mono (Nat.lt_succ_self _))⟩
  contradiction

theorem top_iff (s : Provisional H) (top : RootTop (decodeHead H) (forest ([]::K.cols))) :
    Window H ↔ gate H ≠ none ∨ entry 0 K = true := by
  by_cases g : gate H = none
  · have eq := top.2.2
    unfold gate at g
    rw [g] at eq
    change forest ([]::K.cols) = decodeHead H at eq
    rw [window_iff s.toShape,or_iff_right (not_not.mpr g),test,← eq]
    cases K with
    | node R => cases R <;> rfl
  exact iff_of_true (gate_window s g) (.inl g)

theorem guard_iff (s : Provisional H) (tr : Trace [] [] D L)
    (p : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (top : RootTop (decodeHead H) (forest ([]::K.cols))) :
    Window H ↔ gate H ≠ none ∨ readTest D L = true := by
  rw [top_iff s top,pre_iff p,trace_iff tr]
end R5ZFrontBTWindow
