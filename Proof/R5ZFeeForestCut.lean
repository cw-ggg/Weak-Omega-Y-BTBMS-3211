import R5ZFeeForestCodes
/-! §9.4 真前缀的处理。下一棵的根不越过前一棵的根，真后裔严格超过它。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x y i j u v m f q d r k n : ℕ} {s t : Symbol} {U V X Y : Word}

def Exit (s : Symbol) (X : Word) := ∀ a W, X = a::W → a ≤ s

theorem Exit.map (e : Exit s X) (q d : ℕ) : Exit (s.map (moved q d)) (moveWord q d X) := by
  intro a W w
  cases X with
  | nil => contradiction
  | cons z L =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj w
    exact (map_strict (moved_strict q d)).monotone (e _ _ rfl)

theorem extract (l : ∀ a ∈ U, s < a) (h : ∀ b ∈ V, s < b) (e : Exit s X) (f : Exit s Y) :
    U ++ X < V ++ Y ↔ U < V ∨ U = V ∧ X < Y := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => simp
    | cons b V =>
      suffices X < b :: (V ++ Y) by simpa using this
      cases X with
      | nil => exact .nil
      | cons a X => exact .rel ((e _ _ rfl).trans_lt (h _ List.mem_cons_self))
  | cons a U ih =>
    cases V with
    | nil =>
      have b : Y < a :: (U ++ X) := by
        cases Y with
        | nil => exact .nil
        | cons z Y => exact .rel ((f _ _ rfl).trans_lt (l _ List.mem_cons_self))
      simp [b.not_gt]
    | cons b V =>
      have k := ih (fun _ t => l _ (List.mem_cons_of_mem _ t)) (fun _ t => h _ (List.mem_cons_of_mem _ t))
      simp only [List.cons_append,List.cons_lt_cons_iff,List.cons.injEq,k]
      tauto

/-- `U` 含根，`X` 是其后的整段余列。 -/
structure Top (U X : Word) : Prop where
  split : ∃ s W, U = s::W ∧ (∀ a ∈ W, s < a) ∧ Exit s X

theorem Top.lt (l : Top U X) (h : Top V Y) :
    U ++ X < V ++ Y ↔ U < V ∨ U = V ∧ X < Y := by
  obtain ⟨s,W,rfl,a,b⟩ := l.split
  obtain ⟨t,Z,rfl,c,d⟩ := h.split
  by_cases e : s = t
  · subst t
    simp only [List.cons_append,List.cons_lt_cons_iff,List.cons.injEq,extract a c b d,lt_self_iff_false,true_and,false_or]
  simp only [List.cons_append,List.cons_lt_cons_iff,List.cons.injEq,e,false_and,or_false]

theorem Top.le (l : Top U X) (h : Top V Y) :
    U ++ X ≤ V ++ Y ↔ U < V ∨ U = V ∧ X ≤ Y := by
  rw [← not_lt,h.lt l]
  rcases lt_trichotomy U V with a|rfl|a
  · simp [a.not_gt,a,a.ne']
  · simp
  simp [a,a.ne',a.not_gt]

theorem Top.map (p : Top U X) (q d : ℕ) : Top (moveWord q d U) (moveWord q d X) := by
  obtain ⟨s,W,rfl,a,b⟩ := p.split
  refine ⟨_,_,rfl,?_,b.map q d⟩
  intro i y
  obtain ⟨j,u,rfl⟩ := List.mem_map.mp y
  exact map_strict (moved_strict q d) (a j u)

theorem top_rows (o : A.Ordered) (p : RootRange A s x y) (v : ℕ) :
    Top (rows A x y) (rows A y v) :=
  ⟨s,rows A (x+1) y,by rw [rows_cons p.nonempty,p.starts],rows_internal p,
    fun _ _ e => rows_exit o p e⟩

def run (A : Table) (q d i j : ℕ) := moveWord q d (rows A i j)

theorem run_cons (A : Table) (q d : ℕ) (l : i < j) :
    run A q d i j = (records A i).map (moved q d) :: run A q d (i+1) j := by
  rw [run,rows_cons l];rfl

theorem run_split (A : Table) (q d : ℕ) (a : i ≤ j) (b : j ≤ v) :
    run A q d i v = run A q d i j ++ run A q d j v := by
  rw [run,rows_split A a b,moveWord,List.map_append];rfl

theorem run_empty (A : Table) (q d i : ℕ) : run A q d i i = [] := by
  simp [run,rows,moveWord]

theorem run_zero (A : Table) (q i j : ℕ) : run A q 0 i j = rows A i j := by
  have eq : push q 0 = id := by funext i;simp [push]
  unfold run moveWord
  apply map_self
  intro T _
  apply map_self
  intro t _
  have c (h : Addr) : h.map id = h := by
    induction h with
    | sky => rfl
    | tip P i d ih => rw [Addr.map_tip,ih];rfl
  rw [moved,eq,c];rfl

theorem leading (l : i < j) (t : x < y) (e : run A q d i j ≤ run A r n x y) :
    (records A i).map (moved q d) ≤ (records A x).map (moved r n) := by
  rw [run_cons _ _ _ l,run_cons _ _ _ t] at e
  exact (consLe.mp e).elim le_of_lt (fun h => h.1.le)

end
end R5Z.Fee.Pieces.Forest
