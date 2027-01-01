import R5ZHZYBare
/-! 在下层精确保根，在上层仅保祖先。减峰时需要上层行根单一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZBareReverse
open OneY.Normalization OneY.Normalization.Table
variable {A B X Y : Table} {x y i j k q r K g L u v n : ℕ}

structure Single (A : Table) (n : ℕ) : Prop where
  height : ∀ ⦃k q i j⦄, j < n → A k q i j → k ≤ 1
  uniq : ∀ ⦃q r i v j⦄, j < n → A 1 q i j → A 1 r v j → q = r

structure Fit (A B : Table) (n : ℕ) : Prop where
  left : Single A n
  right : Single B n
  low : ∀ ⦃q i j⦄, j < n → A 0 q i j → B 0 q i j
  high : ∀ ⦃q i j⦄, j < n → A 1 q i j → ∃ r, B 1 r i j

theorem Single.restrict (a : Single A n) (e : Same X A x) (l : x ≤ n) : Single X x :=
  ⟨fun _ _ _ _ h p => a.height (h.trans_le l) ((e h).mp p),
    fun _ _ _ _ _ h p t => a.uniq (h.trans_le l) ((e h).mp p) ((e h).mp t)⟩

theorem Fit.restrict (a : Fit A B n) (e : Same X A x) (f : Same Y B x) (l : x ≤ n) : Fit X Y x :=
  ⟨a.left.restrict e l,a.right.restrict f l,
    fun _ _ _ h p => (f h).mpr (a.low (h.trans_le l) ((e h).mp p)),by
      intro q i j h p
      obtain ⟨r,t⟩ := a.high (h.trans_le l) ((e h).mp p)
      exact ⟨r,(f h).mpr t⟩⟩

theorem Single.high_le (a : Single A (x+1)) (p : Peak A x K g y) (e : A 1 q i x) :
    K = 1 ∧ q = g ∧ i ≤ y := by
  have h := a.height (Nat.lt_succ_self x) p.bit
  have b := (p.high e).1
  obtain rfl : K = 1 := by omega
  have eq := a.uniq (Nat.lt_succ_self x) e p.bit
  exact ⟨rfl,eq,(p.high e).2.2 rfl eq⟩

theorem Single.closed (a : Single A (x+1)) (p : Peak A x K g y)
    (e : p.down 1 q i x) : i < y := by
  by_contra! h
  obtain ⟨b,t⟩ := (p.right_iff h).mp e
  obtain ⟨k,r,l⟩ := a.high_le p b
  exact t ⟨le_antisymm l h,k.symm,r⟩

theorem Single.down (a : Single A (x+1)) (p : Peak A x K g y) : Single p.down (x+1) := by
  constructor
  · intro k q i j h e
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · rcases lt_or_ge i y with l|l
      · exact a.height (p.left.trans h) ((p.left_iff l).mp e)
      exact a.height h ((p.right_iff l).mp e).1
    exact a.height h ((p.down_same l).mp e)
  intro q r i v j h e f
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
  · exact a.uniq (p.left.trans h) ((p.left_iff (a.closed p e)).mp e)
      ((p.left_iff (a.closed p f)).mp f)
  exact a.uniq h ((p.down_same l).mp e) ((p.down_same l).mp f)

def Align (K g y L u v : ℕ) : Prop := K = L ∧ y = v ∧ (K = 0 → g = u)

theorem Fit.lower (a : Fit A B (x+1)) (p : Peak A x K g y) (t : Peak B x L u v)
    (off : ¬ Align K g y L u v) : Fit A t.down (x+1) := by
  refine ⟨a.left,a.right.down t,?_,?_⟩
  · intro q i j h e
    have b := a.low h e
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · rcases lt_or_ge i v with l|l
      · exact (t.left_iff l).mpr ((branch (t.lower_path b ((Table.le b).trans l.le)) l).mp b)
      refine (t.right_iff l).mpr ⟨b,?_⟩
      rintro ⟨rfl,rfl,rfl⟩
      have m : K = 0 := by
        have ht := a.left.height h p.bit
        by_contra ne
        obtain rfl : K = 1 := by omega
        obtain ⟨_,s⟩ := a.high h p.bit
        exact (Nat.not_succ_le_zero 0) (t.high s).1
      subst K
      have s := a.low h p.bit
      have z := le_antisymm ((t.high s).2.1 rfl) ((p.high e).2.1 rfl)
      exact off ⟨rfl,le_antisymm ((t.high s).2.2 rfl z) ((p.high e).2.2 rfl z.symm),fun _ => z⟩
    exact (t.down_same l).mpr b
  intro q i j h e
  obtain ⟨r,b⟩ := a.high h e
  refine ⟨r,?_⟩
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
  · rcases lt_or_ge i v with l|l
    · exact (t.left_iff l).mpr ((branch (t.lower_path b ((Table.le b).trans l.le)) l).mp b)
    obtain ⟨rfl,_,le⟩ := a.left.high_le p e
    obtain ⟨_,s⟩ := a.high h p.bit
    obtain ⟨rfl,_,ys⟩ := a.right.high_le t s
    exact (off ⟨rfl,by omega,fun e => by contradiction⟩).elim
  exact (t.down_same l).mpr b

theorem Fit.down (a : Fit A B (x+1)) (p : Peak A x K g y) (t : Peak B x K u y)
    (eq : K = 0 → g = u) : Fit p.down t.down (x+1) := by
  refine ⟨a.left.down p,a.right.down t,?_,?_⟩
  · intro q i j h e
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · rcases lt_or_ge i y with l|l
      · exact (t.left_iff l).mpr (a.low (p.left.trans h) ((p.left_iff l).mp e))
      obtain ⟨b,m⟩ := (p.right_iff l).mp e
      exact (t.right_iff l).mpr ⟨a.low h b,fun z => m ⟨z.1,z.2.1,z.2.2.trans (eq z.2.1.symm).symm⟩⟩
    exact (t.down_same l).mpr (a.low h ((p.down_same l).mp e))
  intro q i j h e
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
  · have il := a.left.closed p e
    obtain ⟨r,b⟩ := a.high (p.left.trans h) ((p.left_iff il).mp e)
    exact ⟨r,(t.left_iff il).mpr b⟩
  obtain ⟨r,b⟩ := a.high h ((p.down_same l).mp e)
  exact ⟨r,(t.down_same l).mpr b⟩
end R5ZBareReverse
