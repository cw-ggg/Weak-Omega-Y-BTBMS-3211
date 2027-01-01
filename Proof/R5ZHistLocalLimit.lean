import R5ZHistLocalComplete
/-! 任意真实付款上限在子段、截短和改号下的读法。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def Each (x z : ℕ) (c : Column) (Q : List Key) :=
  ∀ i, PhysBT.parent (priceRow z c) i = some x → due (priceRow z c) i ≤ Q

def Charge (x z : ℕ) (c : Column) (Q : List Key) :=
  Each x z c Q ∧ ∀ e ∈ c, Limit x (z+1) e.2 Q

theorem limit_iff : Limit x z (forest R) Q ↔ ∀ P c U, R = P ++ c::U → Charge x (z+P.length) c Q := by
  constructor
  · intro h P c U e
    subst R
    refine ⟨h _ _ _ (here _ _ _ _),?_⟩
    rintro ⟨p,H⟩ m B a F v
    have g := h _ _ _ (inside U m v)
    rw [show z+(P ++ [c] ++ B).length=z+P.length+1+B.length by simp;omega] at g
    exact g
  intro h B a F v
  rcases v.cases' with ⟨T,k,_⟩|⟨P,c,T,p,H,U,k,u,g,rfl⟩
  · exact (h _ _ _ k).1
  rw [show z+(P ++ [c] ++ U).length=z+P.length+1+U.length by simp;omega]
  exact (h _ _ _ k).2 _ u _ _ _ g

theorem limit_empty (x z : ℕ) (Q : List Key) : Limit x z Tree.empty Q :=
  fun _ _ _ v => (empty_no_place v).elim

theorem limit_mono (h : Limit x z V Q) (e : Q ≤ s) : Limit x z V s :=
  fun _ _ _ v i m => (h _ _ _ v i m).trans e

theorem limit_cons : Limit x z (forest (c::R)) Q ↔ Charge x z c Q ∧ Limit x (z+1) (forest R) Q := by
  rw [limit_iff,limit_iff]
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

theorem limit_append : Limit x z (forest (P ++ R)) Q ↔ Limit x z (forest P) Q ∧
    Limit x (z+P.length) (forest R) Q := by
  induction P generalizing z with
  | nil => exact ⟨fun h => ⟨limit_empty _ _ _,h⟩,And.right⟩
  | cons b P ih =>
    rw [List.cons_append,limit_cons,ih,limit_cons,and_assoc,show z+(b::P).length=z+1+P.length by simp;omega]

theorem each_move (l : w ≤ z) :
    Each (shiftVal w d x) (z+d) (move w d c) (fees w d Q) ↔ Each x z c Q := by
  have h := moved_inner d l c
  unfold PhysBT.row at h
  unfold Each
  simp only [h,moved_parent,moved_due,Option.map_eq_some_iff,(ker_shiftVal_strictMono w d).injective.eq_iff,
    exists_eq_right,← not_lt,fees_lt]

theorem limit_move (l : w ≤ z) :
    Limit (shiftVal w d x) (z+d) (shift w d G) (fees w d Q) ↔ Limit x z G Q := by
  induction n : sizeOf G using Nat.strongRecOn generalizing z G with
  | ind m ih =>
    cases G with
    | node R =>
      have step {P : Stack} {a : Column} {T : Stack} (e : R = P ++ a::T) :
          Charge (shiftVal w d x) (z+P.length+d) (move w d a) (fees w d Q) ↔ Charge x (z+P.length) a Q := by
        rw [Charge,Charge,each_move (by omega : w ≤ z+P.length)]
        apply and_congr_right';rw [move,mapCol_eq_map,List.forall_mem_map]
        apply forall_congr';intro v;apply forall_congr';intro u
        have k := List.sizeOf_lt_of_mem (show a ∈ R by rw [e];simp)
        have h := List.sizeOf_lt_of_mem u
        have t : sizeOf v.2 < m := by
          cases v;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at h;simp;omega
        rw [show z+P.length+d+1=z+P.length+1+d by omega]
        exact ih _ t (by omega) rfl
      change Limit _ _ (shift _ _ (forest R)) _ ↔ _
      rw [Phys.shift_cols,limit_iff,limit_iff]
      constructor
      · intro h P c T e
        have f := h (P.map (move w d)) _ _ (by rw [e,List.map_append,List.map_cons])
        rw [List.length_map,show z+d+P.length=z+P.length+d by omega] at f
        exact (step e).mp f
      intro h P c T e
      obtain ⟨Q,b,U,k,rfl,rfl,rfl⟩ := split_map e
      rw [List.length_map,show z+d+Q.length=z+Q.length+d by omega]
      exact (step k).mpr (h _ _ _ k)

theorem each_prefix (h : Each x z (l ++ c) Q) : Each x z l Q := by
  intro i m
  obtain ⟨a,k,_⟩ := Option.map_eq_some_iff.mp m
  have y := (List.getElem?_eq_some_iff.mp k).1
  have pay : PhysBT.parent (priceRow z (l ++ c)) i = some x := by
    rw [priceRow,List.map_append,PhysBT.parent,List.getElem?_append_left (by exact y)];exact m
  have s := h _ pay
  rw [priceRow,List.map_append,due,cutQuery,keys_append,List.take_append_of_le_length
    (by rw [keys_length];exact y)] at s
  exact s

end R5Z.HistLocal
