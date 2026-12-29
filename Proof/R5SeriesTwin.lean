import R5SeriesJump

/-! 祖先列相同则底值相同。连续相等的数值反过来也给出相同的列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
noncomputable section
variable {A B : Table} {x y a b i : ℕ} {h g : Addr} {s t : Expr}

structure Twin (A B : Table) (x y : ℕ) : Prop where
  before : Same A B x
  last : ∀ {h i}, A h i x ↔ B h i y

theorem Twin.down (w : Twin A B x y) (l : x ≤ y) (p : Peak A x h a) (q : Peak B y g b) :
    Twin p.down q.down x y := by
  have u := p.high (w.last.mpr q.bit)
  have v := q.high (w.last.mp p.bit)
  obtain rfl := le_antisymm u.1 v.1
  obtain rfl := le_antisymm (u.2 rfl) (v.2 rfl)
  refine ⟨p.down_same.trans (w.before.trans (q.down_same.symm.restrict ?_)),?_⟩
  · exact l
  intro g i
  rcases lt_or_ge i b with r|r
  · rw [p.left_iff r,q.left_iff r]; exact w.before p.left
  rw [p.right_iff r,q.right_iff r,w.last]

theorem twin_last (u : 0 < len s) (v : 0 < len t) (l : len s ≤ len t) (m n : ℕ)
    (z : Twin (code (snoc s u m)) (code (snoc t v n)) (len s) (len t)) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨_,_,q,_⟩ := snoc_down v n
      exact (snoc_blank u (z.last.mpr q.bit)).elim
  | succ m ih =>
    obtain ⟨_,_,p,r⟩ := snoc_down u m
    cases n with
    | zero => exact (snoc_blank v (z.last.mp p.bit)).elim
    | succ n =>
      obtain ⟨_,_,q,w⟩ := snoc_down v n
      have b := z.down l p q
      rw [r,w] at b
      exact congrArg Nat.succ (ih n b)

theorem exists_twin (_w : A.n = x+1) (o : A.Ordered) :
    ∃ B : Table, B.n = x+2 ∧ B.Ordered ∧ B.Same A (x+1) ∧ Twin A B x (x+1) := by
  have u := A.fits x
  have v : Fits A (x+1) (col A x) := ⟨fun ⦃_ _⦄ t =>
    ⟨(u.shape t).1,Nat.lt_succ_of_lt (u.shape t).2⟩,u.branch,u.lower,u.finite,u.localOrder⟩
  have z : (A.put (x+1) _ v).Ordered := by
    apply o.put
    intro i h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|t
    · exact .refl _ _
    exact o t
  refine ⟨_,rfl,z,put_same _,(put_same v).symm.restrict (Nat.le_succ x),?_⟩
  exact (put_last v).symm

theorem snoc_repr (o : B.Ordered) (u : 0 < len s) (w : B.n = len s+1)
    (a : Same B (code s) (len s)) : ∃ m, B = code (snoc s u m) := repr_last u B w a o

theorem twin_code (u : 0 < len s) (m : ℕ) (v : 0 < len (snoc s u m)) :
    Twin (code (snoc s u m)) (code (snoc (snoc s u m) v m)) (len s) (len (snoc s u m)) := by
  have a := code_order (snoc s u m)
  obtain ⟨B,w,o,p,e⟩ := exists_twin (show (code (snoc s u m)).n = len s+1 by simp) a
  obtain ⟨n,rfl⟩ := snoc_repr o v (by simpa using w) (by simpa using p)
  rw [← snoc_len s u m] at e
  obtain rfl := twin_last u v (by simp) _ _ e
  exact e


theorem twin_peak (u : 0 < len s) (m : ℕ) (v : 0 < len (snoc s u m))
    (t : (code (snoc s u m)) G 0 (len s)) :
    (code (snoc (snoc s u m) v (m+1))).Peak (len (snoc s u m)) G (len s) := by
  let A := code (snoc s u m)
  let B := code (snoc (snoc s u m) v (m+1))
  obtain ⟨g,i,p,b⟩ := snoc_down v m
  have k := snoc_len s u m
  have y := twin_code u m v
  have r := snoc_pre v (m+1)
  have l := p.left
  have empty {h} : ¬ p.down h (len s) (len (snoc s u m)) := by
    rw [b]
    exact fun e => lt_irrefl _ (lt (y.last.mpr e))
  have h' : i = len s := by
    by_contra ne
    have z : i < len s := by omega
    have o : Dom (col B (len (snoc s u m))) (col B (len s)) (len s) := code_order _ (by omega)
    apply p.lt_down.not_ge
    intro a h j e f
    rcases (show a ≤ len s by omega).eq_or_lt with eq|q
    · subst a
      exact (empty ((p.far_iff z).mpr e)).elim
    have same {g a} : B g a (len s) ↔ p.down g a (len (snoc s u m)) := by
      rw [b]; exact (r (by omega)).trans y.last
    obtain ⟨b,g,p',w,m0,d⟩ := o q e (mt same.mp f)
    exact ⟨b,g,p',by omega,same.mp m0,d⟩
  subst i
  have ge : G ≤ g := minG p.bit
  have eq := ge.eq_of_not_lt fun l => empty (p.edge_iff.mpr
    ⟨Loc.of_bit ((r (by omega)).mpr t),l⟩)
  rw [eq];exact p

end
end R5Series
