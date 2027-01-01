import R5ZHistLocalJoin
/-! 附高的同层首父不越过宿主。若起首是单裸宿主列，则整件没有任何更早父。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

structure Attachment (z : ℕ) (H : Forest) : Prop where
  frame : ∀ c ∈ H.cols, PhysBT.below z c = true
  plain : H.cols.head? = some [(z,Tree.empty)] → ∀ e ∈ gword H, ∀ x : ℕ, BT.parent e = ↑x → z ≤ x

def Nested (z : ℕ) (V : Forest) := ∀ P c F, Place z V P c F → ∀ e ∈ c, Attachment (z+P.length) e.2

def Inside (z : ℕ) (a : Column) := ∀ e ∈ a, Attachment z e.2 ∧ Nested (z+1) e.2

theorem Nested.frame (h : Nested z V) : Framed z V := fun _ _ _ v p F m => (h _ _ _ v (p,F) m).frame

theorem Nested.weak (h : Nested z V) (lt : w < z) : Weak w z V := by
  intro P a F v p H m f e k eq
  have b := (h _ _ _ v (p,H) m).plain f e k _ eq
  exact lt.not_ge ((Nat.le_add_right z P.length).trans b)

theorem below_move (l : w ≤ z) (d : ℕ) (c : Column) :
    PhysBT.below (z+d) (move w d c) = PhysBT.below z c := by
  cases c with
  | nil => rfl
  | cons v c =>
    change decide (z+d ≤ shiftVal w d v.1) = decide (z ≤ v.1)
    rw [← show shiftVal w d z=z+d by rw [shiftVal,if_pos l],Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,(ker_shiftVal_strictMono w d).le_iff_le]

theorem start_move (l : w ≤ z) :
    (shift w d H).cols.head? = some [(z+d,Tree.empty)] ↔ H.cols.head? = some [(z,Tree.empty)] := by
  have e : [(z+d,Tree.empty)] = move w d [(z,Tree.empty)] := by
    simp [move,mapCol_eq_map,shiftVal,l,Tree.empty,Tree.map,Tree.mapCols]
  rw [e,PhysBT.shift_cols,List.head?_map,Option.map_eq_some_iff]
  simp only [(move_inj w d).eq_iff,exists_eq_right]

theorem attach_move (l : w ≤ z) : Attachment (z+d) (shift w d H) ↔ Attachment z H := by
  have eq (b : ℕ) := (ker_shiftVal_strictMono w d).le_iff_le (a := z) (b := b)
  rw [show shiftVal w d z=z+d by rw [shiftVal,if_pos l]] at eq
  constructor
  · intro h
    constructor
    · intro c m
      rw [← below_move l d]
      exact h.frame _ (by rw [PhysBT.shift_cols];exact List.mem_map_of_mem m)
    intro f e m x a
    apply (eq x).mp
    apply h.plain ((start_move l).mpr f) (GAtom.map (shiftVal w d) e)
    · rw [shift,gword_map];exact List.mem_map_of_mem m
    change (BT.parent e).map (shiftVal w d) = _
    rw [a];rfl
  intro h
  constructor
  · rw [PhysBT.shift_cols,List.forall_mem_map]
    intro c m;rw [below_move l];exact h.frame _ m
  intro f e m x a
  rw [shift,gword_map] at m
  obtain ⟨b,u,rfl⟩ := List.mem_map.mp m
  change (BT.parent b).map (shiftVal w d) = _ at a
  generalize y : BT.parent b = v at a
  induction v using WithBot.recBotCoe with
  | bot => exact (WithBot.bot_ne_coe a).elim
  | coe q =>
    have k : shiftVal w d q = x := WithBot.coe_injective a
    rw [← k];exact (eq q).mpr (h.plain ((start_move l).mp f) _ u _ y)

theorem nested_iff : Nested z (forest R) ↔ ∀ P a T, R = P ++ a::T → Inside (z+P.length) a := by
  constructor
  · intro h P a T eq e m
    subst R
    refine ⟨h _ _ _ (here _ _ _ _) _ m,?_⟩
    obtain ⟨p,F⟩ := e
    intro B c H v b u
    have y := h _ _ _ (inside T m v) b u
    rw [show z+(P ++ [a] ++ B).length=z+P.length+1+B.length by simp;omega] at y
    exact y
  intro h P a H v e m
  rcases v.cases' with ⟨T,k,_⟩|⟨B,c,T,p,F,U,k,u,g,rfl⟩
  · exact (h _ _ _ k _ m).1
  rw [show z+(B ++ [c] ++ U).length=z+B.length+1+U.length by simp;omega]
  exact (h _ _ _ k _ u).2 _ _ _ g _ m

end R5Z.HistLocal
