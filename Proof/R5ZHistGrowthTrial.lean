import R5ZHistGrowthRead
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 没有强制最低回复，去链保留原表。 -/
theorem Ladder.unpeeled (u : Ladder x n R) (A : Stack) : Peels A (forest R) (forest R) := by
  have off : ¬ Pop A R := by
    rintro ⟨P,c,d,r,_,f⟩
    rw [List.append_assoc,List.singleton_append] at r
    rw [(u.slot r).1,nextMin,unmarked] at f;contradiction
  cases R using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton P c =>
    have h := (u.slot (P := P) (T := []) rfl).1
    rw [h,bar,List.replicate_add (n+P.length+2) 1] at off ⊢
    exact .flat (.done off) (.inl rfl)

theorem Ladder.unchanged (u : Ladder x (n+1) R) (z w : ℕ) :
    Drops w (fee (n+3)) z (forest R) (forest R) := by
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,t⟩
  generalize e : forest R = F at t
  cases t with
  | @bare _ P l h =>
    have eq := Tree.node.inj e
    have c := (u.slot (P := P) (T := []) eq).1
    rw [c,amount_eq] at h
    have less : fee (n+3) < fee (n+1+P.length+3) :=
      (strictMono_nat_of_lt_succ gt) (by omega)
    exact less.not_ge h
  | @inner _ p P l H K f =>
    have eq := Tree.node.inj e
    have c := (u.slot (P := P) (T := []) eq).1
    have m : (p,H) ∈ bar (x+P.length) (n+1+P.length+3) := by rw [← c];simp
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
    generalize a : (Tree.empty : Forest) = D at f
    cases f <;> simp [lastBit,Tree.empty] at a

theorem Ladder.trial (u : Ladder 0 (n+1) T) (v : Ladder 1 (n+1) R) (sh : shift 0 1 (forest T) = forest R) :
    Introduce [] [] (fee (n+3)) (forest T) (forest R) := by
  refine ⟨_,_,u.unpeeled _,?_,sealed_close (v.good.2.2.2 _).1 v.good.1.1⟩
  rw [List.length_nil,sh];exact v.unchanged _ _

theorem Ladder.close (u : Ladder 0 n T) (sh : shift 0 1 (forest T) = forest R) :
    Closes [[]] (project 0 (forest R)) (forest T) := by
  rw [← sh,project_shift];exact sealed_close (u.good.2.2.2 _).1 u.good.1.1

end R5Z.HistGrowth
