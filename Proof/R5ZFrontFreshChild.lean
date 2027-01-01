import R5ZFrontFreshPacket

/-! 一般价包只观察拆出双宿主后写出的第一列。首孩子允许任意回删和后文。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZFrontBTWindow (height)
open R5ZRaisedBT (twice)
open R5ZSelfPacketBT (seed)
open R5ZStableCrownBT (Prune)
open R5ZFullTowerPacket (StackRun push)
variable {z u p n k : ℕ} {a b c : Column} {F G : Forest} {P R T : Stack} {path : List ℕ}

def Starts (z : ℕ) (a : Column) := ∃ l, a = (z,Tree.empty)::l ∧ Earlier z l

theorem prune_start (q : p < z) (h : Prune p F a b) (s : Starts z a) : Starts z b := by
  induction h with
  | stop => exact s
  | @pop a b e x _ ih =>
    apply ih
    obtain ⟨l,y,t⟩ := s
    cases a with
    | nil =>
      have h := (List.cons.inj y).1
      have g := x.1;rw [h] at g
      exact q.ne (Eq.symm g) |>.elim
    | cons v a =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj y
      exact ⟨_,rfl,fun _ m => t _ (List.mem_append_left _ m)⟩

theorem stack_start (h : StackRun a b c) (s : Starts z a) (v : Earlier z b) : Starts z c := by
  induction h with
  | nil => exact s
  | @cons a b c e t p _ ih =>
    have l := v _ (.head _)
    obtain ⟨u,rfl,q⟩ := prune_start l p s
    apply ih _ (fun _ m => v _ (.tail _ m))
    refine ⟨_,rfl,?_⟩
    intro y m
    rcases List.mem_append.mp m with m|m
    · exact q _ m
    rw [List.mem_singleton.mp m];exact l

theorem starts_lt (h : Starts z a) : tokens a < tokens (twice z) := by
  obtain ⟨l,rfl,u⟩ := h
  apply List.Lex.cons
  cases l with
  | nil => exact List.Lex.nil
  | cons v l => exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (u v (.head _))))

theorem child (q : p < z) (v : Earlier z b) (T : Stack) (n : ℕ) :
    forest (List.replicate n (twice z) ++ b.foldl push (seed z p)::T) < height z (n+1) := by
  apply front_bound
  intro a R e
  cases e
  apply starts_lt
  apply stack_start (R5ZSelfPacketBT.stack_iff.mpr rfl) _ v
  exact ⟨_,rfl,fun _ m => by rw [List.mem_singleton.mp m];exact q⟩

theorem path_child (prev : ∀ i ∈ path, i < z) (hit : path[k]? = some p)
    (raw : ∀ e ∈ b, e.1 ∈ path.take (k+1)) (T : Stack) (n : ℕ) :
    forest (List.replicate n (twice z) ++ b.foldl push (seed z p)::T) < height z (n+1) :=
  child (prev p (List.mem_of_getElem? hit))
    (fun e m => prev e.1 (List.mem_of_mem_take (raw e m))) T n

/-- 空孩子时 `children` 对值部逐列写入。 -/
def valueRow (z k : ℕ) (a : Column) := if a = [] then [(z,(Tree.empty : Forest))] else move 0 k a

def valueFee (z n : ℕ) (R : Stack) :=
  forest (List.replicate n (twice z) ++ R.map (valueRow z (z+1+n)))

theorem too_high (l : tokens (twice z) < tokens a) (T : Stack) (n : ℕ) :
    ¬ Capped z (forest (List.replicate n (twice z) ++ a::T)) := by
  rintro ⟨k,b⟩
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact b.not_gt (by rfl)
    | succ k =>
      rw [height,List.replicate_succ] at b
      exact b.not_gt ((board_lt _ _).mpr (List.Lex.rel l))
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at b
    cases k with
    | zero => exact b.not_gt (by rfl)
    | succ k =>
      rw [height,List.replicate_succ,lead] at b
      exact ih k (b.resolve_left (lt_irrefl _)).2

theorem value_iff (z n : ℕ) (R : Stack) :
    Capped z (valueFee z n R) ↔ R = [] ∨ R.head? = some [] := by
  cases R with
  | nil => exact iff_of_true ⟨n,by simp [valueFee,height,forest]⟩ (.inl rfl)
  | cons a R =>
    cases a with
    | nil =>
      refine iff_of_true ⟨n+1,(front_bound z n ?_).le⟩ (.inr rfl)
      intro a T e
      rw [List.map_cons] at e
      cases e;exact List.Lex.cons List.Lex.nil
    | cons v a =>
      refine iff_of_false ?_ (by simp)
      rw [valueFee,List.map_cons,valueRow,if_neg (List.cons_ne_nil _ _)]
      apply too_high
      apply List.Lex.rel
      apply Prod.Lex.lt_iff.mpr;left
      change z < shiftVal 0 (z+1+n) v.1
      rw [shiftVal,if_pos (Nat.zero_le _)];omega

theorem value_rows (h : Table 0 R) (z k : ℕ) : Table k (R.map (valueRow z k)) := by
  have g := (table_map (w:=0) (d:=k) le_rfl).mpr h
  rw [Nat.zero_add] at g
  generalize k = t at g ⊢
  suffices ∀ i, Table i (R.map (move 0 t)) → Table i (R.map (valueRow z t)) from this t g
  clear h g
  intro i
  induction R generalizing i with
  | nil => exact id
  | cons a R ih =>
    rw [List.map_cons,List.map_cons,table_cons,table_cons]
    rintro ⟨x,y⟩
    refine ⟨?_,ih _ y⟩
    rw [valueRow];split
    · intro p F m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact bare _
    exact x

/-- 只记录价包实际写出的开头。双宿主和第一孩子以后的内容任意。 -/
inductive Fee : ℕ → Forest → Prop where
  | value {z n : ℕ} {R : Stack} : R = [] ∨ R.head? = some [] → Fee z (valueFee z n R)
  | kid {z k p n : ℕ} {path : List ℕ} {b : Column} {T : Stack} :
      (∀ i ∈ path, i < z) → path[k]? = some p → (∀ e ∈ b, e.1 ∈ path.take (k+1)) →
      Fee z (forest (List.replicate n (twice z) ++ b.foldl push (seed z p)::T))

theorem Fee.capped (h : Fee z F) : Capped z F := by
  cases h with
  | value h => exact (value_iff _ _ _).mpr h
  | kid prev hit raw => exact ⟨_,(path_child prev hit raw _ _).le⟩

theorem charge_row (u p : ℕ) (h : ∀ e ∈ b, Fee z e.2) :
    Prices z (b.foldl push (seed u p)) :=
  stack_prices (R5ZSelfPacketBT.stack_iff.mpr rfl) (seed_prices _ _ _) (fun i F m => (h (i,F) m).capped)

theorem pad_row {Y : Column} (pad : R5ZStableCrownBT.Pad u a p Y) (h : ∀ e ∈ Y, Fee z e.2) : Prices z a := by
  intro i F m
  by_cases v : F = Tree.empty
  · subst F;exact bare _
  exact (h (i,F) (R5ZFrontBTReturn.pad_mem pad m v)).capped

end R5ZFrontFresh
