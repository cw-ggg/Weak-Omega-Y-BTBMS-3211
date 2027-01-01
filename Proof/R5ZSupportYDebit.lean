import R5ZSupportYJoin
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {g h : Addr} {q : ℕ}

theorem still_child (b : A.Peak x h a) (l : G < h) (k : A.Child p x) (e : Loc A a G) :
    b.down.Child p x := by
  have y := le_of_not_gt (fun m => k.last m (touch b.bit))
  refine ⟨?_,?_⟩
  · rcases y.eq_or_lt with rfl|y
    · exact touch (b.edge_iff.mpr ⟨e,l⟩)
    exact b.survives k.path y.ne'
  rintro i v ⟨_,u⟩
  exact k.last v (touch ((b.far_iff (y.trans_lt v)).mp u))

theorem lowest (k : A.Child p x) (f : ∀ ⦃g i⦄, A g i x → g = G) : A.Peak x G p := by
  obtain ⟨_,m⟩ := k.path
  exact ⟨f m ▸ m,fun t => ⟨(f t).le,fun _ => le_of_not_gt (fun z => k.last z (touch t))⟩⟩

theorem paid (w : len s = x+1) (v : len t = a+1) (l : a ≤ p)
    (j : (code s).Child p x) (k : (code t).Child q a) (b : Same (code s) (code t) a)
    (r : ∀ ⦃i⦄, i < a → Loc (code t) i G)
    (f : ∀ ⦃g i⦄, i < a → ((code s) g i x ↔ (code t) g i a))
    (e : ∀ ⦃g i⦄, a ≤ i → (code s) g i x → g = G) :
    num s.val x + num t.val q = num s.val p + num t.val a := by
  generalize y : num t.val a = n
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    obtain ⟨_,_,u⟩ := (split_last (code t) a).resolve_left (by
      obtain ⟨_,m⟩ := k.path;exact fun h => h m)
    rcases (minG u.bit).eq_or_lt with h|h
    · have m : ∀ ⦃g i⦄, (code t) g i a → g = G := fun ⦃_ _⦄ z =>
        ((u.high z).1.trans h.ge).antisymm (minG z)
      have q' := low_digit v (lowest k m)
      have r' := low_digit w (lowest j (by
        intro g i t;rcases lt_or_ge i a with i|i
        · exact m ((f i).mp t)
        exact e i t))
      omega
    rename_i H i
    have u' : (code s).Peak x H i := by
      refine ⟨(f u.left).mpr u.bit,?_⟩
      intro g i t;rcases lt_or_ge i a with z|z
      · exact u.high ((f z).mp t)
      exact ⟨(e z t).le.trans h.le,fun m => (h.ne ((e z t).symm.trans m)).elim⟩
    have g := still_child u h k (r u.left)
    have g' := still_child u' h j ((b.loc u.left).mpr (r u.left))
    have c := (u'.down_same.restrict (l.trans j.path.lt.le)).trans (b.trans u.down_same.symm)
    have y' : ∀ ⦃g i⦄, i < a → (u'.down g i x ↔ u.down g i a) := by
      intro g m w
      rcases lt_or_ge m i with t|t
      · rw [u'.left_iff t,u.left_iff t];exact b u.left
      rw [u'.right_iff t,u.right_iff t,f w]
    have e' : ∀ ⦃g i⦄, a ≤ i → u'.down g i x → g = G :=
      fun ⦃_ _⦄ z m => e z ((u'.far_iff (u.left.trans_le z)).mp m)
    have r' : ∀ ⦃i⦄, i < a → Loc u.down i G := fun ⦃_⦄ z => (u.down_same.loc z).mpr (r z)
    obtain ⟨s',w',d,n₁,n₂⟩ := Figure.Affine.reduce w u'
    obtain ⟨t',v',d',m₁,m₂⟩ := Figure.Affine.reduce v u
    rw [←d] at g' c y' e';rw [←d'] at g c y' r'
    have b' := ih _ (by omega : num t'.val a < n) w' v' g' g c r' y' e' rfl
    rw [n₁ _ j.path.lt,m₁ _ k.path.lt] at b';omega

theorem base_loc (u : Thin s) (l : i < len s) : Loc (code s) i G := by
  rcases Nat.eq_zero_or_pos i with rfl|i
  · exact Loc.head _ _ _
  exact Loc.of_bit (u.link i (l.trans_eq (code_n _).symm))

theorem get_child (u : Thin s) (l : 0 < i) (y : i < len s) : ∃ q, (code s).Child q i := by
  classical
  have b := touch (u.link l (y.trans_eq (code_n _).symm))
  exact ⟨_,Nat.findGreatest_spec (P:=fun p => (code s).Touch p i) l.le b,
    fun f z => f.not_ge (Nat.le_findGreatest z.lt.le z)⟩

theorem bad_digit (w : len s = x+1) (u : Strong s) (h : (code s).Peak x second a)
    (j : (code s).Child p x) (k : (code s).Child q a) :
    num s.val x = num s.val p + 1 + num s.val a - num s.val q := by
  have f : ∀ ⦃g i⦄, a ≤ i → h.down g i x → g = G := by
    intro g i l b
    obtain ⟨t,v⟩ := (h.right_iff l).mp b
    exact (minG t).eq_or_lt.resolve_right (fun y => v.not_ge (above_min u.toThin t y)) |>.symm
  have e := still_child h gap j (base_loc u.toThin (by have := h.left;omega))
  let r := Dynamics.take s (a+1)
  have v : len r = a+1 := List.length_take.trans (min_eq_left (by change a+1 ≤ len s;have := h.left;omega))
  have b : Same (code r) (code s) (a+1) := by unfold r;rw [code_take];exact take_same _ _
  have z := (h.down_same.restrict h.left.le).trans (b.symm.restrict (Nat.le_succ _))
  have t : ∀ ⦃g i⦄, i < a → (h.down g i x ↔ (code r) g i a) :=
    fun ⦃_ _⦄ l => (h.left_iff l).trans (b.symm (Nat.lt_succ_self _))
  obtain ⟨s',w',d,n₁,n₂⟩ := Figure.Affine.reduce w h
  rw [←d] at e z t f
  have c := paid w' v (le_of_not_gt fun v => j.last v (touch h.bit)) e (k.change b (Nat.lt_succ_self _)) z
    (fun ⦃_⦄ l => (b.loc (Nat.lt_succ_of_lt l)).mpr (base_loc u.toThin (by have := h.left;omega))) t f
  rw [n₁ _ j.path.lt] at c
  change num s'.val x + num (s.val.take _) q = num s.val p + num (s.val.take _) a at c
  rw [num_take _ (Nat.lt_succ_of_lt k.path.lt),num_take _ (Nat.lt_succ_self _)] at c;omega
end R5Z.Letter.SupportY
