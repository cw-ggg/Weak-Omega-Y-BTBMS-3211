import R5ZHistEntryTable
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem Blocks.last (h : Blocks x n k R) (e : R = P ++ [c]) : ∃ y j, c = bar y (n+j+3) := by
  obtain ⟨i,_,⟨_,_,U,f,_⟩|⟨_,rfl,_⟩⟩ := h.slot (T := []) e
  · contradiction
  exact ⟨_,i,rfl⟩

theorem Blocks.unpeeled (u : Blocks x n k R) (l : A.length=x+1) : Peels A (forest R) (forest R) := by
  have off : ¬ Pop A R := by
    rintro ⟨P,c,d,r,_,f⟩
    rw [List.append_assoc,List.singleton_append] at r
    obtain ⟨i,_,⟨a,rfl,_⟩|⟨_,rfl,_⟩⟩ := u.slot r
    · rw [nextMin,l,a,show x+1+2*i=x+2*i+1 by omega,leafNoMark] at f;contradiction
    rw [nextMin,unmarked] at f;contradiction
  cases R using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton P c =>
    obtain ⟨_,j,rfl⟩ := u.last rfl
    rw [bar,List.replicate_add (n+j+2) 1] at off ⊢
    exact .flat (.done off) (.inl rfl)
theorem Blocks.unchanged (u : Blocks x (n+1) k R) (z w : ℕ) :
    Drops w (fee (n+3)) z (forest R) (forest R) := by
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,t⟩
  generalize e : forest R = F at t
  cases t with
  | @bare _ P l h =>
    have eq := Tree.node.inj e
    obtain ⟨y,j,c⟩ := u.last eq
    rw [c,amount_eq] at h
    have less : fee (n+3) < fee (n+1+j+3) :=
      (strictMono_nat_of_lt_succ gt) (by omega)
    exact less.not_ge h
  | @inner _ p P l H K f =>
    have eq := Tree.node.inj e
    obtain ⟨y,j,c⟩ := u.last eq
    have m : (p,H) ∈ bar y (n+1+j+3) := by rw [← c];simp
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
    generalize a : (Tree.empty : Forest) = D at f
    cases f <;> simp [lastBit,Tree.empty] at a

theorem Blocks.trial (u : Blocks 0 (n+1) k T) (v : Blocks 1 (n+1) k R) :
    Introduce [] [] (fee (n+3)) (forest T) (forest R) := by
  refine ⟨_,_,u.unpeeled rfl,?_,sealed_close (v.good.2.2.2 _ rfl).1 v.good.1.1⟩
  rw [List.length_nil,u.lift (d := 1) v le_rfl];exact v.unchanged _ _

theorem Blocks.close (u : Blocks 0 n k T) (v : Blocks 1 n k R) :
    Closes [[]] (project 0 (forest R)) (forest T) := by
  rw [← u.lift (d := 1) v le_rfl,project_shift];exact sealed_close (u.good.2.2.2 _ rfl).1 u.good.1.1

theorem leafGate (n : ℕ) (R : Stack) : Allowed 0 [] (forest ([(0,forest [bar 1 1])] :: R)) (fee (n+3)) := by
  exact ⟨(bare_gate n []).1,by intro _ e;contradiction⟩

theorem leafCrown (n : ℕ) : History.crown 0 [] (fee n) [[(0,forest [bar 1 1])]] = bar 0 n := by
  apply (price_eq 2 _ _).mp
  rw [History.crown,List.length_singleton,show (0:ℕ)+1+1=2 by rfl,head_relative (by decide) _ (early_fee _ _),reply,row_eq];simp [rest,priceRow]

theorem Blocks.draw (h : Blocks 2 (n+1) k R) (v : Blocks 1 (n+1) k T) :
    Draw 0 [] (fee (n+3)) (forest ([(0,forest [bar 1 1])]::bar 0 (n+3)::R))
      [[(0,forest [bar 1 1])]] R (forest T) := by
  have cut := splitGate (R := R) (by
    intro P a U e
    cases P with
    | nil => obtain rfl := (List.cons.inj e).1;exact .inr (leafBig _)
    | cons => simp at e) (crown_below base.host.ear base.host.sorted (early_fee 0 (n+3)) (sorted_fee _)
      [[(0,forest [bar 1 1])]])
  rw [List.length_nil,leafCrown] at cut
  refine ⟨leafGate _ _,cut.1,by rw [leafCrown];exact cut.2,?_⟩
  change (shift 1 1 (forest T)).cols = top 2 _ _
  rw [v.lift h le_rfl,h.high];rfl
end R5Z.HistEntry
