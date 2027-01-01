import R5ZHistLocalStore
/-! 同一水平层、相同底父的任意两列，按各自相对价字比较。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

abbrev paysFirst (c : Column) (x : ℕ) := c.head?.map Prod.fst = some x

theorem first_parent (z : ℕ) : PhysBT.parent (priceRow z c) 0 = some x ↔ paysFirst c x := by
  cases c <;> exact Iff.rfl

theorem first_moved (w d : ℕ) : paysFirst (move w d c) (shiftVal w d x) ↔ paysFirst c x := by
  cases c with
  | nil => simp [paysFirst,move,mapCol_eq_map]
  | cons a c =>
    change some (shiftVal w d a.1) = some (shiftVal w d x) ↔ some a.1 = some x
    rw [Option.some.injEq,Option.some.injEq,(ker_shiftVal_strictMono w d).injective.eq_iff]

theorem first_lt (f : Earlier z c) (g : paysFirst c x) : x < z := by
  obtain ⟨b,e,rfl⟩ := Option.map_eq_some_iff.mp g
  exact f _ (List.mem_of_mem_head? (by rw [e];simp))

theorem first_ge (g : PhysBT.below z c = true) (m : paysFirst c x) : z ≤ x := by
  cases c with
  | nil => contradiction
  | cons v c => exact (Option.some.inj m) ▸ (of_decide_eq_true g : z ≤ v.1)

theorem price_shift_le (l : w ≤ x) (k : w ≤ z) (d : ℕ) (a c : Column) :
    tokens (priceRow (x+d) (move w d a)) ≤ tokens (priceRow (z+d) (move w d c)) ↔
    tokens (priceRow x a) ≤ tokens (priceRow z c) := by
  have eq := moved_inner d l a
  have eq' := moved_inner d k c
  unfold PhysBT.row at eq eq'
  rw [eq,eq']
  let f : Token Key → Token Key := fun t => toLex (stepSlot w d (ofLex t))
  have mon : StrictMono f := by
    intro u v uv
    rcases Prod.Lex.lt_iff.mp uv with h|⟨e,t⟩
    · exact Prod.Lex.lt_iff.mpr (.inl ((ker_shiftVal_strictMono _ _) h))
    exact Prod.Lex.lt_iff.mpr (.inr ⟨congrArg (shiftVal _ _) e,(kappa_strictMono _ _ _) t⟩)
  rw [← not_lt,← not_lt]
  have u (R : Row Key) : tokens (moved w d R) = (tokens R).map f := by
    rw [tokens,moved,List.map_map,tokens,List.map_map];rfl
  rw [u,u,list_map_lt_iff (mon.strictMonoOn Set.univ) (fun _ _ => trivial) (fun _ _ => trivial)]

def Later (z : ℕ) (a : Column) (T : Stack) :=
  ∀ x, paysFirst a x → ∀ P c R, T = P ++ c::R → paysFirst c x →
    tokens (priceRow (z+1+P.length) c) ≤ tokens (priceRow z a)

def Ranked (z : ℕ) (T : Stack) := ∀ P a R, T = P ++ a::R → Later (z+P.length) a R

theorem ranked_cons : Ranked z (a::T) ↔ Later z a T ∧ Ranked (z+1) T := by
  constructor
  · intro h
    refine ⟨h [] _ _ rfl,fun P c R e => ?_⟩
    simpa [Nat.add_assoc,add_comm 1] using h (a::P) c R (by rw [e];rfl)
  rintro ⟨u,h⟩ P c R e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact u
  | cons d P =>
    rw [show z+(d::P).length=z+1+P.length by simp;omega]
    exact h P c R (List.cons.inj e).2

theorem ranked_drop (h : Ranked z (P ++ R)) : Ranked (z+P.length) R := by
  intro U a T e
  simpa only [List.length_append,Nat.add_assoc] using h (P ++ U) a T (by rw [e,List.append_assoc])

theorem ranked_prefix (h : Ranked z T) (pre : R <+: T) : Ranked z R := by
  obtain ⟨W,rfl⟩ := pre
  intro P a U e x m B c V g y
  exact h _ _ (U ++ W) (by rw [e,List.append_assoc,List.cons_append]) x m B c (V ++ W)
    (by rw [g,List.append_assoc,List.cons_append]) y

theorem ranked_unmove (l : w ≤ z) (h : Ranked (z+d) (T.map (move w d))) : Ranked z T := by
  intro P a U e x m B c V g y
  have k := h (P.map (move w d)) _ _ (by rw [e,List.map_append,List.map_cons]) _
    ((first_moved w d).mpr m) (B.map (move w d)) _ _ (by rw [g,List.map_append,List.map_cons])
    ((first_moved w d).mpr y)
  rw [List.length_map,List.length_map,show z+d+P.length+1+B.length=z+P.length+1+B.length+d by omega,
    show z+d+P.length=z+P.length+d by omega] at k
  exact (price_shift_le (by omega) (by omega) _ _ _).mp k

theorem next_first (m : nextMin z c = some a) : paysFirst a z := by
  have e := next_low m (by simp [Noninc] : Noninc ([] : List Key)) (nil_le_list _)
  rw [PhysBT.send,if_neg (List.not_lt_nil _),BT.g,rest,List.head?_drop,pos,cursor_nil_right] at e
  exact (first_parent (z+1)).mp e

theorem later_chain (h : Earlier z a) (l : z ≤ y) (T : Stack) (m : closeLevel y c = T) : Later z a T := by
  intro x f P b R e v
  have k : (closeLevel y c)[P.length]? = some b := by
    rw [m,e,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨_,u⟩ := chain_step k
  have eq := Option.some.inj (v.symm.trans (next_first u))
  have lt := first_lt h f
  omega

theorem ranked_min (h : Line z c) : Ranked z (c::closeLevel z c) := by
  induction m : debt (priceRow z c) using Nat.strongRecOn generalizing z c with
  | ind i ih =>
    rw [ranked_cons]
    refine ⟨later_chain h.ear le_rfl _ rfl,?_⟩
    rw [close_eq]
    cases n : nextMin z c with
    | none => simp [Ranked]
    | some a => exact ih _ ((debt_min n).trans_eq m) (next_line h n) rfl

end R5Z.HistLocal
