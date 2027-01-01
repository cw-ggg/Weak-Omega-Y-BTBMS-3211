import R5ZHistRunGap
/-! 最低链各次写入的所有槽都闭合。整件来自供应列，新的 K 只有成对裸笔。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p j : ℕ} {A B P U R T : Stack} {a b c : Column} {D V : Forest}

theorem pair_none (x p z : ℕ) : nextMin z (pair x p) = none := by
  have f : mark (priceRow z (pair x p)) = none := by
    apply List.find?_eq_none.mpr
    intro i m
    have h : i < 2 := List.mem_range.mp m
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> exact Bool.false_ne_true
  rw [nextMin,f]

theorem floor_seal (A : Stack) (eq : relKey z V = floorFee j p) : Sealed A V := by
  have e : V = mount z (floorFee j p) := by
    rw [← eq];exact ((mount_relative z 0 V).trans (shift_zero _ V)).symm
  have form : ∀ a ∈ V.cols, ∃ q, a = pair z q := by
    intro a k
    rw [e,floor_cols,List.mem_append,List.mem_singleton] at k
    rcases k with k|k
    · exact ⟨_,(List.mem_replicate.mp k).2⟩
    exact ⟨_,k⟩
  cases V with
  | node T =>
    refine .node ?_ ?_
    · intro P a R d t _ n
      obtain ⟨q,rfl⟩ := form a (by change a ∈ T;rw [t];simp)
      rw [pair_none] at n;contradiction
    intro P a R t y g
    obtain ⟨q,rfl⟩ := form a (by change a ∈ T;rw [t];simp)
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl <;> exact seal_empty _

theorem next_slots (pub : Public (A ++ [c]) A.length) (s : Slots A c)
    (n : nextMin A.length c = some a) : Slots (A ++ [c]) a := by
  have made : (closeLevel A.length c)[0]? = some a := by rw [close_eq,n];rfl
  rintro ⟨p,F⟩ v
  rcases chain_height made v with ⟨_,_,k,rfl⟩|⟨_,_,_,_,f⟩
  · exact (buffered pub [c] a).seal (s _ k)
  exact floor_seal _ f

theorem seal_level (pub : Public (A ++ [c]) A.length) (s : Slots A c) :
    Sealed A (forest (c :: closeLevel A.length c)) := by
  induction m : debt (priceRow A.length c) using Nat.strongRecOn generalizing A c with
  | ind i ih =>
    rw [close_eq]
    cases e : nextMin A.length c with
    | none =>
      refine seal_cons.mpr ⟨s,?_,seal_empty _⟩
      intro _ _ f;rw [e] at f;contradiction
    | some a =>
      refine seal_cons.mpr ⟨s,?_,?_⟩
      · intro _ _ f;rw [e] at f;cases f;exact ⟨_,_,rfl,le_rfl⟩
      have v : Forced A [] c a := ⟨by simpa [Active] using pub,e⟩
      have p : Public (A ++ [c] ++ [a]) (A ++ [c]).length := by simpa [Active] using v.next
      have k : debt (priceRow (A ++ [c]).length a) < i := by simpa using (debt_min e).trans_eq m
      have q := ih _ k p (next_slots pub s e) rfl
      simpa using q

theorem last_seal (h : Horizontal A P c (forest (P ++ c::R))) (s : Slots (A ++ P) c) :
    Sealed (A ++ P) (forest (c::R)) := by
  have k := remove_horizontal (B := P) (P := []) (by simpa using h)
  generalize t : forest ([] ++ c::R) = F at k
  cases k with
  | off f =>
    have eq : R = [] := (List.cons.inj (Tree.node.inj t)).2
    rw [eq]
    exact seal_cons.mpr ⟨s,fun _ pub _ => (f (by simpa using pub)).elim,seal_empty _⟩
  | on f =>
    have eq : R = closeLevel (A ++ P).length c := (List.cons.inj (Tree.node.inj t)).2
    rw [eq];exact seal_level (by simpa using f) s

theorem splice {w d : ℕ} (gap : Gap w d A B) (h : Sealed B (forest (P.map (move w d) ++ a::T)))
    (le : single a ≤ single (move w d c)) (s : Sealed (A ++ P) (forest (c::R))) :
    Sealed A (forest (P ++ c::R)) := by
  induction P generalizing A B with
  | nil => simpa using s
  | cons b P ih =>
    obtain ⟨u,v,r⟩ := seal_cons.mp h
    refine seal_cons.mpr ⟨?_,?_,ih (gap.append [b]) r (by simpa using s)⟩
    · intro e m
      apply (gap.append [b]).seal.mp
      exact u (shiftVal w d e.1,shift w d e.2) (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨e,m,rfl⟩)
    apply gap.next.mp
    intro y f g
    obtain ⟨l,L,e,k⟩ := v y f g
    cases P with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨_,_,rfl,k.trans le⟩
    | cons t P =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨_,_,rfl,k⟩

end R5Z.HistRun
