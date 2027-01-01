import R5ZFanPermit

/-! `letters.cpp:8–25` 的帽。只有末列末槽一路向内传递末笔标记。 -/
set_option maxHeartbeats 1400000
namespace R5ZFan
open BTBMS BTBMS.Scan BTBMS.Closure
variable {α β : Type}

def finish (f g : α → β) (xs : List α) := xs.dropLast.map f ++ xs.getLast?.toList.map g

theorem finish_snoc (f g : α → β) (xs : List α) (x : α) :
    finish f g (xs ++ [x]) = xs.map f ++ [g x] := by
  rw [finish,List.dropLast_concat,List.getLast?_concat];rfl

theorem finish_cons (f g : α → β) (xs : List α) (x : α) (n : xs ≠ []) :
    finish f g (x :: xs) = f x :: finish f g xs := by
  obtain ⟨l,y,rfl⟩ := (List.eq_nil_or_concat xs).resolve_left n
  rw [List.concat_eq_append,← List.cons_append,finish_snoc,finish_snoc];rfl

def Keep (cs : Column) : Prop := cs.length = 1 ∧ (cs.headD (0,.empty)).2 = .empty
instance (cs : Column) : Decidable (Keep cs) := by unfold Keep;infer_instance

def tip (go : Forest → Forest) (cs : Column) (e : ℕ × Forest) : ℕ × Forest :=
  (if Keep cs ∧ e = (0,.empty) then 0 else e.1+1,go e.2)

def capCol (go : Forest → Forest) (c : Column) : Column :=
  finish (fun e => (e.1+1,Tree.map Nat.succ e.2)) (tip go c.dropLast) c

def step (go : Forest → Forest) (E : Forest) : Forest :=
  .node (finish (Tree.mapCol Nat.succ) (capCol go) E.cols)

def run (n : ℕ) := Nat.rec (motive:=fun _ => Forest → Forest) (Tree.map Nat.succ)
  (fun _ go => step go) n

def capBT (E : Forest) := run (mu E+1) E

def lift (E : Forest) : Forest := .node (doubleRoot :: (capBT (.node E.cols.tail)).cols)

theorem stable (n : ℕ) (E : Forest) (h : mu E < n) : run n E = step capBT E := by
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change step (run n) E = _
    rw [step,step,finish,finish]
    congr 2
    apply List.map_congr_left
    intro c m
    have b := List.mem_of_mem_getLast? (show c ∈ E.cols.getLast? from Option.mem_toList.mp m)
    obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp b
    rw [capCol,capCol,finish,finish]
    congr 1
    apply List.map_congr_left
    intro e w
    have k := List.mem_of_mem_getLast? (show e ∈ c.getLast? from Option.mem_toList.mp w)
    have l := mu_lt_of_colAt_E2 [] E i (col:=c) (by rw [Tree.colAt,Tree.forestAt,Option.bind_some];exact r) k
    have j := ih n (by omega) e.2 (by omega)
    have y : capBT e.2 = step capBT e.2 := ih (mu e.2+1) (by omega) e.2 (by omega)
    rw [tip,tip,j,← y]

theorem cap_eq (E : Forest) : capBT E = step capBT E := stable _ E (Nat.lt_succ_self _)

theorem cap_empty : capBT .empty = .empty := by rw [cap_eq];rfl

theorem cap_snoc (cs : List Column) (c : Column) :
    capBT (.node (cs ++ [c])) = .node (cs.map (Tree.mapCol Nat.succ) ++ [capCol capBT c]) := by
  rw [cap_eq,step,Tree.cols,finish_snoc]

theorem cap_col (c : Column) (e : ℕ × Forest) :
    capCol capBT (c ++ [e]) = Tree.mapCol Nat.succ c ++ [tip capBT c e] := by
  rw [capCol,List.dropLast_concat,finish_snoc,treeMapCol_eq_map]

theorem keep_last (p : ℕ) : capCol capBT [(p,.empty),(0,.empty)] = [(p+1,.empty),(0,.empty)] := by
  change capCol capBT ([(p,.empty)] ++ [(0,.empty)]) = _
  rw [cap_col,tip,if_pos (by exact ⟨⟨rfl,rfl⟩,rfl⟩),cap_empty];rfl

theorem pred_col (c : Column) : Tree.mapCol Nat.pred (Tree.mapCol Nat.succ c) = c := by
  rw [treeMapCol_map,show Nat.pred ∘ Nat.succ = id from rfl,treeMapCol_id]

theorem uncap (E : Forest) : Tree.map Nat.pred (capBT E) = E := by
  induction E using (measure mu).wf.induction with
  | h E ih =>
    obtain ⟨cs⟩ := E
    rcases List.eq_nil_or_concat cs with rfl|⟨cs,c,rfl⟩
    · rw [show Tree.node ([] : List Column) = Tree.empty from rfl,cap_empty];rfl
    rw [List.concat_eq_append] at ih ⊢
    have k : Tree.mapCol Nat.pred (capCol capBT c) = c := by
      rcases List.eq_nil_or_concat c with rfl|⟨c,e,rfl⟩
      · rfl
      have t : mu e.2 < mu (Tree.node (cs ++ [c.concat e])) :=
        mu_lt_of_colAt_E2 [] _ cs.length (col:=c.concat e) (by simp [Tree.colAt,Tree.forestAt,Tree.cols])
          (by simp [List.concat_eq_append])
      have m := ih _ t
      rw [List.concat_eq_append,cap_col, treeMapCol_eq_map,List.map_append,← treeMapCol_eq_map,← treeMapCol_eq_map,pred_col,Tree.mapCol,Tree.mapCol,tip,m]
      split
      · next h => rw [h.2];rfl
      rfl
    rw [cap_snoc,Tree.map,treeMapCols_eq_map,List.map_append,List.map_map,List.map_cons,List.map_nil,k,
      show Tree.mapCol Nat.pred ∘ Tree.mapCol Nat.succ = id from funext pred_col,List.map_id]

theorem unlift (E : Forest) : Tree.map Nat.pred (.node (lift E).cols.tail) = .node E.cols.tail := by
  have t (f : Forest) : Tree.node f.cols = f := by cases f;rfl
  rw [lift,Tree.cols,List.tail_cons,t,uncap]
end R5ZFan
