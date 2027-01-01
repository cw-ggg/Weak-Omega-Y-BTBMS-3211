import R5ZHistGrowthLadder
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- 单列原件来自二号种子的实展开。 -/
theorem bare_std (n : ℕ) : IsStd (forest [[],bar 0 (n+1)]) := by
  apply IsStd.expand n (.seed 2)
  have e : tailLayer (seed 2) = 1 := by rfl'
  rw [expand,e,bar,List.replicate_succ]
  simp only [seed,Tree.cols]
  rfl

theorem bare_crown (n : ℕ) : History.crown 0 [] (fee n) [] = bar 0 n := by
  apply (price_eq 1 _ _).mp
  rw [History.crown,List.length_nil,Nat.add_zero,head_relative (by omega) _ (early_fee _ _),reply,row_eq]
  simp [rest,priceRow]

theorem no_pure (n : ℕ) (R : Stack) : pureTop 0 [] (forest (bar 0 (n+3)::R)) = none := by
  have nil : mark (priceRow 0 []) = none := rfl
  have pay : PhysBT.parent (priceRow (0+1) (bar 0 (n+3))) 0 = some 0 := rfl
  simp only [pureTop,nil,Tree.cols,List.head?_cons,Option.bind_some,Option.pure_def,pay,
    same_charge,List.isEmpty_nil,ite_true,high_fee n,guard,Option.bind_eq_bind]
  rfl

theorem bare_gate (n : ℕ) (R : Stack) : Allowed 0 [] (forest (bar 0 (n+3)::R)) (fee (n+3)) := by
  constructor
  · rw [port,if_neg (by simp [hit,priceRow,cutQuery,keys,fee,nu,List.replicate_succ])];simp [BT.g,rest,priceRow]
  intro _
  rw [no_pure];simp

theorem Ladder.all_high (u : Ladder x (n+1) R) : top x (fee (n+3)) R = R := by
  have y : ∀ P c U, R = P ++ c::U → TestHigh x (fee (n+3)) (x+1+P.length) c := by
    intro P c U e
    rw [(u.slot e).1]
    cases P with
    | nil => exact .inr (by simp only [List.length_nil,Nat.add_zero,same_charge];exact gt _)
    | cons a P => exact .inl ⟨x+(a::P).length,rfl,by simp⟩
  have t := divide x (fee (n+3)) R
  cases eq : bottom x (fee (n+3)) R with
  | nil => rw [eq,List.append_nil] at t;exact t
  | cons a L =>
    rw [eq] at t
    exact ((read_high _ _ _ R).2.2 a L t.symm (y _ _ _ t.symm)).elim

theorem Ladder.read (u : Ladder 1 (n+1) R) :
    Draw 0 [] (fee (n+3)) (forest (bar 0 (n+3)::R)) [] R (forest R) := by
  have off : test 0 (fee (n+3)) 1 (bar 0 (n+3)) = false := by
    rw [← Bool.not_eq_true,test_spec,TestHigh,same_charge]
    have h : PhysBT.parent (priceRow 1 (bar 0 (n+3))) 0 = some 0 := rfl
    simp [h]
  have e : top 0 (fee (n+3)) (bar 0 (n+3)::R) = [] := by simp [top,spanHigh,off]
  refine ⟨bare_gate _ _,e.symm,?_,?_⟩
  · rw [bottom,Tree.cols,e,bare_crown];rfl
  rw [List.length_nil,shift_zero,Nat.add_zero,u.all_high];rfl

theorem Ladder.stops (u : Ladder x (n+1) R) (g : Protect.Port) (a : g.x = x) (b : g.s = fee (n+3)) :
    Protect.beta g (forest R) = Tree.empty := by
  cases R with
  | nil => exact le_antisymm (Protect.beta_le _ _) (empty_le_D3 _)
  | cons c R =>
    rw [(u.slot (P := []) rfl).1]
    apply paid_zero
    rw [Protect.Port.start,a,b,row_eq]
    simp only [List.length_nil,Nat.add_zero]
    refine ⟨[(x,Tree.empty)],?_⟩
    rw [show n+1+3=n+3+1 by omega,bill,bill,fee,fee,List.replicate_add (n+3) 1,List.map_append];rfl

theorem Ladder.only (u : Ladder 0 n R) (k : KeyOK 0 s) (m : Matched 0 [] s (forest R)) : s = fee (n+3) := by
  obtain ⟨P,T,_,_,e⟩ := match_layout m
  have f := first_crown k.2.2 k.2.1 [] P
  have y := (u.slot e).1
  rw [y] at f
  have l : 0+P.length = 0 := Option.some.inj f
  obtain rfl := List.eq_nil_of_length_eq_zero (show P.length = 0 by omega)
  exact (reply_first (by simp [Earlier] : Earlier 0 []) _ k.2.2).symm.trans
    ((congrArg (firstBill 0) y).trans (bill_eq 0 _))

end R5Z.HistGrowth
