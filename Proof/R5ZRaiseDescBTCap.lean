import R5ZRaiseDescBTOuter
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

/- 只沿末列的末个附高向内走。 -/
inductive Fix : List Column → Prop where
  | atTip {cs : List Column} {p : ℕ} : cs.getLast? = some [(p,.empty),(1,.empty)] → Fix cs
  | inner {cs : List Column} {c : Column} {p : ℕ} {F : Forest} : cs.getLast? = some c → c.getLast? = some (p,F) → Fix F.cols → Fix cs

theorem snocSize {a b : Column} (frontEq : ∀ p, stays p a = stays p b)
    (v : vis [a] = vis [b]) (cs : List Column) : vis (cs ++ [a]) = vis (cs ++ [b]) := by
  induction cs using (measure List.length).wf.induction with
  | h cs ih =>
    cases cs with
    | nil => exact v
    | cons c cs =>
      rw [List.cons_append,List.cons_append]
      cases g : port c with
      | none => rw [keep g,keep g,ih _ (Nat.lt_succ_self _)]
      | some p =>
        obtain rfl := port_iff.mp g
        rw [weak,weak]
        by_cases k : cs.dropWhile (stays p) = []
        · have hi : ∀ x ∈ cs, stays p x = true := by
            have z : segment p cs ++ cs.dropWhile (stays p) = cs := List.takeWhile_append_dropWhile
            rw [k,List.append_nil] at z;exact fun _ m => in_segment (z.symm ▸ m : _ ∈ segment p cs)
          rw [List.dropWhile_append_of_pos hi,List.dropWhile_append_of_pos hi,List.dropWhile_cons,
            List.dropWhile_cons,frontEq];split
          · rfl
          rw [v]
        have past (x : Column) : (cs ++ [x]).dropWhile (stays p) = cs.dropWhile (stays p) ++ [x] := by
          have e : Exit p (cs.dropWhile (stays p) ++ [x]) := by
            have t := exit_drop p cs
            revert t k;cases cs.dropWhile (stays p) with
            | nil => simp
            | cons => exact fun _ t => t
          have t := (split_segment (cs:=segment p cs) (fun _ m => in_segment m) e).2
          rwa [← List.append_assoc,segment,List.takeWhile_append_dropWhile] at t
        rw [past,past,ih _ (drop_lt p _ _)]

theorem capNonempty (a : (capBT d).cols = []) : d.cols = [] := by
  have z := congrArg Tree.cols (uncap d);rw [ker_map_cols,a] at z;exact z.symm

theorem capFront (c : Column) (p : ℕ) : stays p (capCol capBT c) = stays p (Tree.mapCol Nat.succ c) := by
  rcases List.eq_nil_or_concat c with rfl|⟨cs,e,rfl⟩
  · rfl
  rw [List.concat_eq_append,cap_col];cases cs with
  | nil => rw [tip,if_neg (by simp [Keep])];rfl
  | cons => rfl

theorem capPort (c : Column) (k : port c = none) : port (capCol capBT c) = none := by
  rcases List.eq_nil_or_concat c with rfl|⟨cs,e,rfl⟩
  · rfl
  rw [List.concat_eq_append,cap_col]
  cases cs with
  | nil =>
    obtain ⟨j,⟨xs⟩⟩ := e
    cases z : capBT (.node xs) with
    | node ys =>
      cases ys with
      | nil =>
        have eq : xs = [] := capNonempty (d:=.node xs) (by rw [z];rfl)
        subst xs;contradiction
      | cons => simp only [tip,z];rfl
  | cons a cs =>
    cases g : port _ with
    | none => rfl
    | some j =>
      have := congrArg List.length (port_iff.mp g)
      simp [treeMapCol_eq_map,bare] at this

theorem rowSnoc (a : Column) (e : ℕ × Forest) : rowSize (a ++ [e]) = rowSize a + vis e.2.cols := by
  simp [rowSize]

theorem capSize (cs : List Column) : vis (capBT (.node cs)).cols = vis cs := by
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    rcases List.eq_nil_or_concat cs with rfl|⟨cs,c,rfl⟩
    · rfl
    rw [List.concat_eq_append] at ih ⊢
    rw [cap_snoc,Tree.cols]
    have u : vis [capCol capBT c] = vis [Tree.mapCol Nat.succ c] := by
      cases g : port c with
      | some p =>
        obtain rfl := port_iff.mp g
        change vis [capCol capBT ([] ++ [(p,.empty)])] = _
        rw [cap_col,tip,if_neg (by simp [Keep]),cap_empty];rfl
      | none =>
        rw [keep (capPort c g),keep (mappedPort _ g),mapRow (strictMono_nat_of_lt_succ (fun _ => Nat.lt_succ_self _))]
        rcases List.eq_nil_or_concat c with rfl|⟨c,e,rfl⟩
        · rfl
        rw [List.concat_eq_append] at ih ⊢
        have t := inner_lt (show e ∈ c ++ [e] by simp) []
        have l := mu_app cs [c ++ [e]]
        have bound : mass e.2.cols < mass (cs ++ [c ++ [e]]) := by unfold mass at *;omega
        have eq := ih _ bound;rw [R5ZPaste.node_cols] at eq
        rw [cap_col,rowSnoc,rowSnoc,mapRow (strictMono_nat_of_lt_succ (fun _ => Nat.lt_succ_self _)),tip,eq]
    rw [snocSize (capFront c) u,← List.map_singleton,← List.map_append,
      mapSize (strictMono_nat_of_lt_succ (fun _ => Nat.lt_succ_self _))]

theorem fixedTip (c : Column) (p : ℕ) : capCol capBT c ≠ [(p,.empty),(1,.empty)] := by
  intro h
  have a := uncap (.node ([] ++ [c]))
  rw [cap_snoc,h] at a
  have t : pair p.pred = c := (List.cons.inj (Tree.node.inj a)).1
  rw [← t,show pair p.pred = [(p.pred,.empty),(0,.empty)] from rfl,keep_last] at h
  simp at h

theorem capFixed (d : Forest) : ¬ Fix (capBT d).cols := by
  induction d using (measure mu).wf.induction with
  | h d ih =>
    obtain ⟨cs⟩ := d
    rcases List.eq_nil_or_concat cs with rfl|⟨cs,c,rfl⟩
    · intro k;cases k <;> contradiction
    rw [List.concat_eq_append] at ih ⊢
    rw [cap_snoc,Tree.cols]
    intro k
    cases k with
    | atTip h => rw [List.getLast?_concat] at h;exact fixedTip _ _ (Option.some.inj h)
    | inner h l m =>
      rw [List.getLast?_concat] at h;obtain rfl := Option.some.inj h
      rcases List.eq_nil_or_concat c with rfl|⟨c,e,rfl⟩
      · contradiction
      rw [List.concat_eq_append,cap_col,List.getLast?_concat] at l
      obtain rfl := congrArg Prod.snd (Option.some.inj l)
      have t : mu e.2 < mu (Tree.node (cs ++ [c.concat e])) :=
        mu_lt_of_colAt_E2 [] _ cs.length (col:=c.concat e) (by simp [Tree.colAt,Tree.forestAt,Tree.cols])
          (by simp [List.concat_eq_append])
      exact ih _ t m

end R5ZRaiseDescBT
