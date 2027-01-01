import R5ZHistRunProject
/-! `high` 从给定挂点连续读到第一次失败。跨出末列时不会丢掉必须跟随的回复。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p : ℕ} {A B P U R T : Stack} {a b c : Column} {D V : Forest} {s : List Key}

def test (x : ℕ) (s : List Key) (z : ℕ) (c : Column) :=
  ((PhysBT.parent (priceRow z c) 0).any (x < ·)) || decide (s < charge x (priceRow z c))

theorem test_spec : test x s z c = true ↔ TestHigh x s z c := by
  unfold test TestHigh
  cases PhysBT.parent (priceRow z c) 0 <;> simp

def spanHigh (x : ℕ) (s : List Key) (z : ℕ) (R : Stack) :=
  R.foldr (fun c (k : ℕ → Stack) n => if test x s n c then c :: k (n+1) else []) (fun _ => []) z

def top (x : ℕ) (s : List Key) (R : Stack) := spanHigh x s (x+1) R

def bottom (x : ℕ) (s : List Key) (R : Stack) := R.drop (top x s R).length

theorem read_high (x z : ℕ) (s : List Key) (R : Stack) :
    let L := spanHigh x s z R
    L <+: R ∧ (∀ P c T, L = P ++ c::T → TestHigh x s (z+P.length) c) ∧
    (∀ c T, R = L ++ c::T → ¬ TestHigh x s (z+L.length) c) := by
  induction R generalizing z with
  | nil => exact ⟨List.prefix_refl _,by simp [spanHigh],by simp [spanHigh]⟩
  | cons b R ih =>
    have eq : spanHigh x s z (b::R) = if test x s z b then b :: spanHigh x s (z+1) R else [] := rfl
    dsimp only
    rw [eq];split
    · rename_i y
      obtain ⟨p,h,k⟩ := ih (z+1)
      refine ⟨List.cons_prefix_cons.mpr ⟨rfl,p⟩,?_,?_⟩
      · intro P c T e
        cases P with
        | nil => obtain ⟨rfl,_⟩ := List.cons.inj e;exact test_spec.mp y
        | cons t P =>
          rw [List.length_cons,show z+(P.length+1)=z+1+P.length by omega]
          exact h _ _ _ (List.cons.inj e).2
      intro c T e
      rw [List.length_cons,show z+(_+1)=z+1+(spanHigh x s (z+1) R).length by omega]
      exact k _ _ (List.cons.inj e).2
    rename_i h
    refine ⟨List.nil_prefix,by simp,?_⟩
    intro c T e
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact fun y => h (test_spec.mpr y)

theorem divide (x : ℕ) (s : List Key) (R : Stack) :
    top x s R ++ bottom x s R = R := by
  have k := List.prefix_iff_eq_take.mp (read_high x (x+1) s R).1
  unfold bottom top
  exact (congrArg (· ++ R.drop (spanHigh x s (x+1) R).length) k).trans (List.take_append_drop _ _)

theorem scanned (x : ℕ) (s : List Key) (R : Stack) : Scanned x s (top x s R) :=
  (read_high x (x+1) s R).2.1

theorem next_high (l : x < z) (f : nextMin z b = some a) (k : single a ≤ single c) :
    TestHigh x s (z+1) c := by
  obtain ⟨p,m,h⟩ := (show ∃ p, PhysBT.parent (priceRow (z+1) a) 0 = some p ∧ x < p from by
    have t := next_low f (by simp [Noninc] : Noninc ([] : List Key)) (nil_le_list _)
    rw [PhysBT.send,if_neg (List.not_lt_nil _),BT.g,rest,List.head?_drop,pos,cursor_nil_right] at t
    exact ⟨_,t,l⟩)
  obtain ⟨a0,Y,y⟩ := (head_iff _ _).mp m
  have u := (price_le (z+1) _ _).mp k
  rw [y] at u
  left
  cases g : priceRow (z+1) c with
  | nil => rw [g] at u;exact ((List.nil_lt_cons _ _).not_ge u).elim
  | cons v W =>
    rw [g,tokens_cons] at u
    refine ⟨_,rfl,h.trans_le ?_⟩
    have q : OY.Physical.tag p a0 ≤ toLex v := (cons_cases u).elim le_of_lt (fun t => t.1.le)
    exact (Prod.Lex.le_iff.mp q).elim le_of_lt (fun t => t.1.le)

theorem high_closed (old : Sealed A (forest R)) (eq : A.length = x+1) (s : List Key) :
    Sealed A (forest (top x s R)) := by
  cases old with
  | node l i =>
    have split := (divide x s R).symm
    refine .node ?_ ?_
    · rw [local_iff] at l ⊢
      intro P c T y b pub n
      have g := split
      rw [y,List.append_assoc,List.cons_append] at g
      obtain ⟨a,U,r,k⟩ := l _ _ _ g b pub n
      cases T with
      | nil =>
        have stop := (read_high x (x+1) s R).2.2 a U
        change R = top x s R ++ a::U → _ at stop
        rw [List.nil_append] at r
        have no := stop (by simpa [r] using split)
        have len : x+1+(top x s R).length = (A ++ P).length+1 := by simp [eq,y];omega
        unfold top at len
        rw [len] at no
        exact (no (next_high (by simp [eq];omega) n k)).elim
      | cons d T =>
        have e := (List.cons.inj r).1
        subst d;exact ⟨_,_,rfl,k⟩
    intro P c T y e m
    rw [y,List.append_assoc,List.cons_append] at split
    exact i _ _ _ split _ m

end R5Z.HistRun
