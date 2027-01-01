import R5ZHistPendingOrder
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare

theorem priorZero (g : Port) (l : x < g.x) (n : ℕ) (R : Stack) :
    beta g (forest (bar x (n+1)::R)) = Tree.empty := by
  have stop : ¬ ahead g g.start (tokens (bar x (n+1))) := by
    intro h
    have z := h.1
    cases e : g.s with
    | nil => rw [receipt,e] at z;exact h.2 (by rw [receipt,e];exact List.nil_prefix)
    | cons a Q =>
      rw [receipt,e,bar,List.replicate_succ] at z
      exact z.not_ge (le_of_lt (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl l))))
  rw [beta,clipped]
  change decodeRows (Guard.finish _ (trim g g.start (tokens (bar x (n+1)) :: _))) = _
  rw [trim_cons,if_neg stop];rfl

theorem richPair : Pair [[]] 0 (fee 3) [[(0,forest [bar 1 1])]] [[(2,forest [bar 3 1])],bar 2 4] := by
  refine ⟨richFixed,?_⟩
  intro j pos same
  obtain ⟨g,x,e⟩ := port_exists (key_fee 0 0)
  change beta j (shift 0 2 (forest [[(0,forest [bar 1 1])],bar 0 4])) ≤ _
  rw [betaShift (Nat.zero_le g.x) (by rw [x];exact pos) (same.trans e.symm) (by rw [e];exact early_fee _ _),
    richBeta g x e];exact le_rfl

theorem richTable (k : KeyOK 0 s) : Table [[]] (forest [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4]) s := by
  intro B x P c R pos eq _ bill high
  have p := bill.pays k.2.1
  have vals := bill.first
  change [[(0,forest [bar 1 1])],bar 0 3,[(2,forest [bar 3 1])],bar 2 4] = _ at eq
  rw [← List.append_assoc] at eq
  have z : x = B.length := by simp at pos;omega
  generalize t : B ++ P = U at eq
  have len := congrArg List.length t
  rw [List.length_append] at len
  cases U with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain rfl : x = 0 := (Option.some.inj p).symm
    obtain rfl := List.eq_nil_of_length_eq_zero (show P.length=0 by simp only [List.length_nil] at len;omega)
    exact ⟨fun _ _ _ => empty_fixed _ _,fun j h _ => (priorZero j (by rw [h];decide : 0 < j.x) 2 _).le⟩
  | cons a U =>
    have ar : [(0,forest [bar 1 1])] = a := (List.cons.inj eq).1
    subst a
    replace eq := (List.cons.inj eq).2
    cases U with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain rfl : x = 0 := (Option.some.inj p).symm
      obtain rfl := List.eq_nil_of_length_eq_zero z.symm
      rw [List.nil_append] at t
      obtain rfl := t
      obtain rfl : s = fee 3 := vals.symm
      exact richPair
    | cons a U =>
      replace eq := (List.cons.inj eq).2
      cases U with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain rfl : x = 2 := (Option.some.inj p).symm
        obtain rfl := List.eq_nil_of_length_eq_zero (show P.length=0 by simp only [List.length_cons,List.length_nil] at len;omega)
        exact ⟨fun _ _ _ => empty_fixed _ _,fun j h _ => (priorZero j (by rw [h];decide : 2 < j.x) 3 _).le⟩
      | cons a U =>
        replace eq := (List.cons.inj eq).2
        cases U with
        | nil =>
          obtain ⟨_,rfl⟩ := List.cons.inj eq
          exact (high.not_ge (empty_le_D3 _)).elim
        | cons => simp at eq
end R5Z.HistPending
