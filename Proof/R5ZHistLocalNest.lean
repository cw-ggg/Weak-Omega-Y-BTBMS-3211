import R5ZHistLocalFrame
/-! 重编号、最低回复与附高形状相容。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem inside_shift (l : w ≤ z) (h : ∀ e ∈ c, Nested (z+1+d) (shift w d e.2) ↔ Nested (z+1) e.2) :
    Inside (z+d) (move w d c) ↔ Inside z c := by
  rw [Inside,move,mapCol_eq_map,List.forall_mem_map,Inside]
  apply forall_congr';intro a;apply forall_congr';intro u
  rw [show z+d+1=z+1+d by omega]
  exact and_congr (attach_move l) (h _ u)

theorem nested_move (l : w ≤ z) : Nested (z+d) (shift w d G) ↔ Nested z G := by
  induction n : sizeOf G using Nat.strongRecOn generalizing z G with
  | ind m ih =>
    cases G with
    | node R =>
      have step {P : Stack} {a : Column} {T : Stack} (e : R = P ++ a::T) :
          Inside (z+P.length+d) (move w d a) ↔ Inside (z+P.length) a := by
        apply inside_shift (by omega)
        intro v u
        have k := List.sizeOf_lt_of_mem (show a ∈ R by rw [e];simp)
        have h := List.sizeOf_lt_of_mem u
        have t : sizeOf v.2 < m := by
          cases v;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at h;simp;omega
        exact ih _ t (by omega) rfl
      change Nested _ (shift _ _ (forest R)) ↔ _
      rw [Phys.shift_cols,nested_iff,nested_iff]
      constructor
      · intro h P c T e
        have f := h (P.map (move w d)) _ _ (by rw [e,List.map_append,List.map_cons])
        rw [List.length_map,show z+d+P.length=z+P.length+d by omega] at f
        exact (step e).mp f
      intro h P c T e
      obtain ⟨Q,b,U,k,rfl,rfl,rfl⟩ := split_map e
      rw [List.length_map,show z+d+Q.length=z+Q.length+d by omega]
      exact (step k).mpr (h _ _ _ k)

theorem attach_empty (z : ℕ) : Attachment z Tree.empty := ⟨by simp [Tree.empty,Tree.cols],by simp [Tree.empty,Tree.cols]⟩

theorem nested_empty (z : ℕ) : Nested z Tree.empty := fun _ _ _ k => (empty_no_place k).elim

theorem nested_cons : Nested z (forest (c::R)) ↔ Inside z c ∧ Nested (z+1) (forest R) := by
  rw [nested_iff,nested_iff]
  constructor
  · intro h
    refine ⟨h [] c R rfl,?_⟩
    intro P a T e
    have u := h (c::P) a T (by rw [e];rfl)
    rw [show z+(c::P).length=z+1+P.length by simp;omega] at u;exact u
  rintro ⟨u,h⟩ P a T e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact u
  | cons b P =>
    rw [show z+(b::P).length=z+1+P.length by simp;omega]
    exact h _ _ _ (List.cons.inj e).2

theorem nested_append : Nested z (forest (P ++ R)) ↔ Nested z (forest P) ∧ Nested (z+P.length) (forest R) := by
  induction P generalizing z with
  | nil => exact ⟨fun h => ⟨nested_empty _,h⟩,And.right⟩
  | cons b P ih =>
    rw [List.cons_append,nested_cons,ih,nested_cons,and_assoc,show z+(b::P).length=z+1+P.length by simp;omega]

theorem floor_inside (eq : relKey z H = floorFee j p) : Attachment z H ∧ Nested (z+1) H := by
  have e : H = mount z (floorFee j p) := by
    rw [← eq];exact ((mount_relative _ 0 H).trans (shift_zero _ H)).symm
  have form : ∀ a ∈ H.cols, ∃ q, a = pair z q := by
    intro a k
    rw [e,floor_cols,List.mem_append,List.mem_singleton] at k
    rcases k with k|k
    · exact ⟨_,(List.mem_replicate.mp k).2⟩
    exact ⟨_,k⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a v
    obtain ⟨q,rfl⟩ := form a v
    simp [pair,PhysBT.below]
  · intro y
    obtain ⟨T,f⟩ := List.head?_eq_some_iff.mp y
    obtain ⟨q,k⟩ := form [(z,Tree.empty)] (by rw [f];simp)
    simp [pair] at k
  rw [← unpack H,nested_iff]
  intro P c T k
  obtain ⟨q,rfl⟩ := form c (by rw [k];simp)
  simp [Inside,pair,attach_empty,nested_empty]

theorem next_inside (u : Inside z c) (m : nextMin z c = some a) : Inside (z+1) a := by
  have f : (closeLevel z c)[0]? = some a := by rw [close_eq,m];rfl
  rintro ⟨p,H⟩ v
  rcases chain_height f v with ⟨_,_,k,rfl⟩|⟨_,_,_,_,e⟩
  · exact ⟨(attach_move le_rfl).mpr (u _ k).1,(nested_move (Nat.le_succ _)).mpr (u _ k).2⟩
  exact floor_inside e

theorem min_nested (h : Inside z c) : Nested z (forest (c::closeLevel z c)) := by
  induction m : debt (priceRow z c) using Nat.strongRecOn generalizing z c with
  | ind i ih =>
    rw [close_eq,nested_cons]
    refine ⟨h,?_⟩
    cases n : nextMin z c with
    | none => exact nested_empty _
    | some a => exact ih _ ((debt_min n).trans_eq m) (next_inside h n) rfl

end R5Z.HistLocal
