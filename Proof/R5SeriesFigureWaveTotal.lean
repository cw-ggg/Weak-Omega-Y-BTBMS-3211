import R5SeriesFigureWaveCore

/-! 在上述三种低尾构造下封闭，覆盖全体局部正指标等价于覆盖新余类。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Series.Figure.Gate.Wave
open Side (weak ordinary)
open BTBMS (Forest)
open Fall (four raise)
variable {K j r i n : ℕ} {p q s t : Data} {H : Data → Prop}

structure Closed (K : ℕ) (H : Data → Prop) extends Zero.Closed K H where
  peak : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → H (Wave.peak (Gate.pack j r p q))
  row : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → ∀ n, H (Wave.row (Gate.pack j r p q) n)
  lower : ∀ {j r n p q t}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → Short K t →
    t.2 < (four (Wave.row (Gate.pack j r p q) n)).2 → H q → H t → H (raise (Wave.row (Gate.pack j r p q) n) t)

theorem Closed.previous (c : Closed K H) : Fall.Closed K H := by
  refine ⟨c.toClosed,?_,?_⟩
  · intro j r p q a g d l h;rw [← row_one];exact c.row a g d l h _
  intro j r p q t a g d l e u h k
  rw [← row_zero (pack j r p q)] at u ⊢;exact c.lower a g d l e u h k

theorem shape_closed (K : ℕ) : Closed K (Shape K true) := by
  refine ⟨⟨fun g => .base (.good g),fun _ _ f a b => .plus a b f,?_⟩,
    fun a g _ l d => .peak a g d l,fun a g _ l d n => .row a g d l n,fun a g _ l _ h d e => .lower a g d l e h⟩
  intro j r p q w _ l d
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact .power w d l
  exact .port w g d l

theorem full (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreY K s.1 → H s) := by
  refine ⟨fun h s d _ => h s d,fun h s d => ?_⟩
  induction s using (measure width).wf.induction with
  | h s ih =>
    by_cases f : CoreY K s.1
    · exact h s d f
    by_cases y : Fall.CoreY K s.1
    · obtain ⟨j,r,p,b,g,m,n,e,_,k,u,z⟩ := reduce d y f
      have w := ih _ k m
      rcases u with o|⟨i,_,_,o|⟨t,l,o⟩⟩
      · rw [o,e];exact c.peak b g m n w
      · rw [o,e];exact c.row b g m n w _
      have a := ih _ (z i t l o).2 t
      have v : H (raise (row (slice s) i) (restore true s)) := by
        rw [e] at l ⊢;exact c.lower b g m n t l w a
      rw [o];exact v
    by_cases a : Zero.CoreY K s.1
    · obtain ⟨j,r,p,b,g,m,n,e,_,k,u⟩ := Fall.reduce d a y
      have w := ih _ k m
      rcases u with o|⟨q,z,t,o,_,v⟩
      · rw [o,e];exact c.previous.four b g m n w
      have l := ih _ v z
      have u : H (raise (slice s) q) := by rw [e] at t ⊢;exact c.previous.lower b g m n z t w l
      rw [o];exact u
    rcases Zero.reduced d a with g|⟨_,_,_,q,w,b,l,rfl,_,k⟩|⟨p,q,u,v,z,rfl,_,_,i,j⟩
    · exact c.good g
    · exact c.pack w b l (ih q k b)
    exact c.plus u v z (ih p i u) (ih q j v)

theorem fullB (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreB K s.2 → H s) := by
  rw [full c];exact forall_congr' (fun _ => forall_congr' (fun d => imp_congr_left (test d)))

theorem total (K : ℕ) : (∀ s, Short K s → Shape K true s) ↔
    (∀ v : List ℕ, (∃ x, Short K (v,x)) → CoreY K v → (weak.inner K v).isSome) := by
  rw [full (shape_closed K)]
  constructor
  · rintro h v ⟨x,a⟩ d;exact (weak_success a).mpr (h _ a d)
  intro h s a c;exact (weak_success a).mp (h s.1 ⟨_,a⟩ c)

theorem totalB (K : ℕ) : (∀ s, Short K s → Shape K true s) ↔
    (∀ x : Forest, (∃ v, Short K (v,x)) → CoreB K x → (ordinary.inner K x).isSome) := by
  rw [fullB (shape_closed K)]
  constructor
  · rintro h x ⟨v,a⟩ c;exact (ordinary_success a).mpr (h _ a c)
  intro h s a c;exact (ordinary_success a).mp (h s.2 ⟨_,a⟩ c)

end R5Series.Figure.Gate.Wave
