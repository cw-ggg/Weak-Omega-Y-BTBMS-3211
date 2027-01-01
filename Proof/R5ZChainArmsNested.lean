import R5ZChainArmsMaximum

/-! 每步余下的内行不等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
variable {A : Table} {h g : Addr} {i j a x k n : ℕ} {p s : Count}

def destCount (s : Count) (x a k : ℕ) (u : Addr) (i j : ℕ) :=
  s (u.map (mv x a k)) (mv x a k i) (mv x a k j)

structure Nested (q : A.Peak x h a) (n : ℕ) (p s : Count) : Prop where
  old : ∀ ⦃u i j k⦄, k ≤ n → 4 ≤ i → j < x → RecordEdge A u i j → stays q n k u i j →
    NeedLE u (destCount s x a k u i j) (p u i j)
  lower : ∀ ⦃u i k⦄, k < n → a < i → RecordEdge A u i x → u < h → stays q n k u i x →
    NeedLT u h (p u i x) (p h a x) ∧ NeedLE u (destCount s x a k u i x) (p u i x)
  root : ∀ ⦃u k⦄, k < n → RecordEdge q.down u a x → u < h → stays q n k u a x →
    NeedLT u h (destCount s x a k u a x) (p h a x)

theorem Nested.step {q : A.Peak x h a} (t : Nested q n p s) (o : Layer A) (l : 4 ≤ a) :
    ∃ δ, RatesStep q n (fees p) (fees s) δ := by
  let f : Addr → ℕ → ℕ → Digits := fun u i k => if a < i then p u i x else destCount s x a k u i x
  obtain ⟨δ,b,m⟩ := maximum o q l (p h a x) f n
  have z := l.trans q.left.le
  have y := o.kinds z q.bit
  refine ⟨δ,b,?_,?_,?_⟩
  · intro u i j k e d r v c
    exact cheaper_move (o.kinds (d.trans (Table.lt v.bit).le) v.bit) l (t.old e d r v c)
  · intro u i k e d r v c
    obtain ⟨t₁,t₂⟩ := t.lower e d r v c
    have u' := o.kinds z r.bit
    have b' := m r.bit (l.trans d.le) e
    simp only [f,if_pos d] at b'
    exact ⟨b' (charge_lt u' y v t₁),cheaper_move u' l t₂⟩
  intro u k e r v c
  have d := ((q.right_iff le_rfl).mp r.bit).1
  have u' := o.kinds z d
  have b' := m d l e
  simp only [f,if_neg (lt_irrefl a)] at b'
  have p' := legal_charge u' l (loc d).root (destCount s x a k u a x)
  exact ⟨_,p'.1,p'.2.1,b' (charge_lt u' y v (t.root e r v c)),(charge_move u' l x k _).le⟩

structure Counting (F : Table → Count → Prop) : Prop where
  trim : ∀ ⦃A p x⦄, F A p → A.n = x+1 → 4 ≤ x → ∃ s, F (A.take x) s ∧
    ∀ ⦃u i j⦄, 4 ≤ i → j < x → RecordEdge A u i j → NeedLE u (s u i j) (p u i j)
  step : ∀ ⦃A p x g a⦄, F A p → A.n = x+1 → ∀ q : A.Peak x g a, 4 ≤ a →
    ∀ n, ∃ s, F (term q (n+1)) s ∧ Nested q (n+1) p s

theorem Counting.book {F : Table → Count → Prop} (y : Counting F) :
    Book (fun T r => Layer T ∧ ∃ p, F T p ∧ r = fees p) := by
  constructor
  · rintro T _ ⟨o,p,_,rfl⟩;exact rated o p
  · rintro T _ x ⟨o,p,g,rfl⟩ w d
    obtain ⟨s,z,h⟩ := y.trim g w d
    refine ⟨fees s,?_,o.trim x,s,z,rfl⟩
    intro u i j l r v;exact stays_price (o.kinds (l.trans (Table.lt v.bit).le) v.bit) (h l r v)
  rintro T _ x h a ⟨o,p,g,rfl⟩ w q d n
  obtain ⟨s,z,t⟩ := y.step g w q d n
  obtain ⟨δ,b⟩ := t.step o d
  exact ⟨_,δ,b,o.copy q d _,s,z,rfl⟩
end R5ZChainArms
