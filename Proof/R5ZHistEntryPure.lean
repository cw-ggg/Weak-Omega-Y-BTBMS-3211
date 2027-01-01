import R5ZHistEntryRead
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.Guard

/-- 首次纯口必为同一件的重复。只用去公共前段后的首件仍等于第一件。 -/
theorem purePower (e : pureTop x b D = some s) :
    ∃ a n, s = List.replicate (n+1) a ∧ positivePure a = true := by
  simp only [pureTop,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at e
  obtain ⟨_,_,c,_,_,_,_,lt,a,_,_,test,eq⟩ := e
  let k := if b.isEmpty then two else amount (priceRow x b)
  have sort : Noninc k := by
    unfold k;split
    · simp [two,Noninc]
    exact nu_noninc _
  have l : k < charge x (priceRow (x+1) c) := by
    by_contra bad
    rw [if_neg bad] at lt;contradiction
  split at test
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨T,u⟩ := List.head?_eq_some_iff.mp yes.2
    rw [u] at l
    have cap : ∀ v ∈ k, v ≤ a := by
      intro v m
      generalize k = W at sort l m
      cases W with
      | nil => contradiction
      | cons z Q =>
        have y : z ≤ a := (List.cons_lt_cons_iff.mp l).elim le_of_lt (fun h => h.1.le)
        rcases List.mem_cons.mp m with rfl|m
        · exact y
        exact ((List.pairwise_cons.mp sort).1 _ m).trans y
    have w : s = nu (k ++ [a]) := (Option.some.inj eq).symm
    have f := nu_noninc (k ++ [a])
    rw [add_eq,nu_of_noninc sort,Guard.add] at f w
    refine ⟨a,(k.reverse.dropWhile (fun v => decide (v < a))).reverse.length,w.trans ?_,yes.1⟩
    rw [List.replicate_succ']
    refine congrArg (· ++ [a]) (List.eq_replicate_length.mpr ?_)
    intro v m
    exact le_antisymm (cap _ (List.mem_reverse.mp ((List.dropWhile_suffix _).subset (List.mem_reverse.mp m))))
      ((List.pairwise_append.mp f).2.2 _ m a List.mem_cons_self)
  contradiction

theorem powerPrefix {a : Key} (lt : List.replicate n a < Q) (cap : ∀ v ∈ Q, v ≤ a) :
    List.replicate n a <+: Q := by
  induction n generalizing Q with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases Q with
    | nil => exact (List.not_lt_nil _ lt).elim
    | cons v Q =>
      rw [List.replicate_succ] at lt ⊢
      obtain ⟨rfl,l⟩ := (List.cons_lt_cons_iff.mp lt).resolve_left (not_lt_of_ge (cap _ List.mem_cons_self))
      exact List.cons_prefix_cons.mpr ⟨rfl,ih l (fun _ m => cap _ (List.mem_cons_of_mem _ m))⟩

/-- 只需查首孩子的首件，并只在它确实向 y 付款时查。 -/
def Small (y : ℕ) (s : List Key) (R : Stack) : Prop :=
  ∀ c, R.head? = some c → paysFirst c y → ∀ a u, s.head? = some a → (firstBill y c).head? = some u → u ≤ a

theorem pureStop (e : pureTop x b D = some s) (fit : Fit (j.x+1) (forest R))
    (cap : Small j.x s R) (key : j.s = s) : beta j (forest R) = Tree.empty := by
  rw [betaTop j fit.2,key]
  cases h : top j.x s R with
  | nil => rfl
  | cons c T =>
    have u := scanned j.x s R
    have sub : top j.x s R <+: R := (read_high _ _ _ _).1
    rw [h] at sub u
    obtain ⟨U,rfl⟩ := sub
    have line := (fit_cons.mp fit).1
    have lt := u [] c T rfl
    rcases lt with ⟨p,v,k⟩|lt
    · exact (k.not_ge (Nat.le_of_lt_succ (first_lt line.ear ((first_parent _).mp v)))).elim
    have p := (charge_over _).mp lt
    have pay := (first_parent _).mp (p.choose_spec.1 0 (Nat.zero_le _))
    have ord := first_sorted line.ord
    change s < nu (firstBill j.x c) at lt
    rw [nu_of_noninc ord] at lt
    obtain ⟨a,n,rfl,_⟩ := purePower e
    apply paid_zero
    rw [Port.start,key]
    refine ((powerPrefix lt ?_).map (fun v => (j.x,v))).trans (full_bill _ _)
    have bound := cap c rfl pay a
    rw [List.replicate_succ] at bound
    generalize firstBill j.x c = W at ord bound ⊢
    cases W with
    | nil => simp
    | cons v W =>
      intro r m
      rcases List.mem_cons.mp m with rfl|m
      · exact bound _ rfl rfl
      exact ((List.pairwise_cons.mp ord).1 _ m).trans (bound _ rfl rfl)
end R5Z.HistEntry
