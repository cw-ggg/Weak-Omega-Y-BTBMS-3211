import R5ZBareReverseStep
/-! 上层接缝不能在被插入的开段取父，故不需要跨段传送其行根。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZBareReverse
open OneY.Normalization OneY.Normalization.Table
variable {A B X Y : Table} {x y i j q d n : ℕ}

def Closed (A : Table) (y x : ℕ) : Prop := ∀ ⦃q i⦄, A 1 q i x → i < y

theorem seam (h : Closed A y x) (l : y < x) (t : Tiles A X y x n) :
    Closed X y (y+n*(x-y)) := by
  intro q i e
  cases n with
  | zero => simp only [Nat.zero_mul,Nat.add_zero] at e;exact Table.lt e
  | succ n =>
    rw [←border_succ l,border,←push_right (n*(x-y)) l.le] at e
    have p := t.block n (Nat.le_succ _)
    have g : pull y (n*(x-y)) i < y := h (p.under e (Nat.lt_succ_self _)
      (Stretch.shift_thin l _ (Table.lt e)))
    unfold pull at g;split at g <;> omega

theorem undo (h : Closed X y (y+d)) (a : Stop X (Stretch.shift y d) 1 q i) :
    push y d (pull y d i) = i := by
  rcases lt_or_ge i y with l|l
  · rw [pull_left _ l.le,push_left _ l]
  rcases lt_or_ge i (y+d) with r|r
  · exact (l.not_gt (h ((shift_stop X 1 q l r).mp a))).elim
  exact push_pull r

theorem locate (l : y+d+1 ≤ j) (r : j < x+d+1) :
    ∃ v, y < v ∧ v < x+1 ∧ (Stretch.shift y d).up v = j := by
  refine ⟨j-d,by omega,by omega,?_⟩
  exact (push_right d (show y ≤ j-d by omega)).trans (by omega)

theorem carry_stop (l : Fit X Y (y+d+1)) (a : Stop X (Stretch.shift y d) 0 q i) :
    Stop Y (Stretch.shift y d) 0 q i := by
  rcases lt_or_ge i y with u|u
  · exact stop_outside _ _ _ (.inl u)
  rcases lt_or_ge i (y+d) with v|v
  · exact (shift_stop _ _ _ u v).mpr (l.low (Nat.lt_succ_self _) ((shift_stop _ _ _ u v).mp a))
  exact stop_outside _ _ _ (.inr v)

theorem Single.slide (a : Single A (x+1)) (p : Slide A X y d (x+1))
    (init : Single X (y+d+1)) (h : Closed X y (y+d)) : Single X (x+d+1) := by
  constructor
  · intro k q i j l e
    rcases lt_or_ge j (y+d+1) with u|u
    · exact init.height u e
    obtain ⟨v,t,r,rfl⟩ := locate u l
    exact a.height r (p.under e r (Stretch.shift_thin t _ (Table.lt e)))
  intro q s i k j l e f
  rcases lt_or_ge j (y+d+1) with u|u
  · exact init.uniq u e f
  obtain ⟨v,t,r,rfl⟩ := locate u l
  have eq : pull y d q = pull y d s := a.uniq r
    (p.under e r (Stretch.shift_thin t _ (Table.lt e)))
    (p.under f r (Stretch.shift_thin t _ (Table.lt f)))
  exact (undo h (p.root_stop (Table.root e) r)).symm.trans
    ((congrArg (push y d) eq).trans (undo h (p.root_stop (Table.root f) r)))

theorem Fit.slide (a : Fit A B (x+1)) (p : Slide A X y d (x+1)) (s : Slide B Y y d (x+1))
    (init : Fit X Y (y+d+1)) (h : Closed X y (y+d)) (b : Closed Y y (y+d)) :
    Fit X Y (x+d+1) := by
  refine ⟨a.left.slide p init.left h,a.right.slide s init.right b,?_,?_⟩
  · intro q i j l e
    rcases lt_or_ge j (y+d+1) with u|u
    · exact init.low u e
    obtain ⟨v,t,r,rfl⟩ := locate u l
    have g := Stretch.shift_thin t d (Table.lt e)
    obtain ⟨⟨z,w⟩,m⟩ := (p r g).mp e
    exact (s r g).mpr ⟨⟨carry_stop init z,carry_stop init w⟩,a.low r m⟩
  intro q i j l e
  rcases lt_or_ge j (y+d+1) with u|u
  · exact init.high u e
  obtain ⟨v,t,r,rfl⟩ := locate u l
  obtain ⟨⟨_,w⟩,m⟩ := (p r (Stretch.shift_thin t d (Table.lt e))).mp e
  obtain ⟨z,c⟩ := a.high r m
  change B 1 z (pull y d i) v at c
  have f := (shift_image s r).mpr c
  rw [undo h w] at f
  exact ⟨_,f⟩

theorem Fit.tiles (a : Fit A B (x+1)) (l : y < x) (h : Closed A y x) (b : Closed B y x)
    (p : Tiles A X y x n) (s : Tiles B Y y x n) : Fit X Y (border x y n+1) := by
  induction n with
  | zero =>
    simp only [border,Nat.zero_mul,Nat.add_zero]
    exact a.restrict p.start s.start le_rfl
  | succ n ih =>
    have m := ih (p.restrict (Nat.le_succ n)) (s.restrict (Nat.le_succ n))
    rw [border_succ l] at m
    exact a.slide (p.block _ le_rfl) (s.block _ le_rfl) m (seam h l p) (seam b l s)
end R5ZBareReverse
