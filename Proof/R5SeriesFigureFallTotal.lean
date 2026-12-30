import R5SeriesFigureFallCore

/-! 对同根幂式及单出口低尾封闭的任意关系，把全部正指标的覆盖要求缩至新余类。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate.Fall
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data} {H : Data → Prop}

structure Closed (K : ℕ) (H : Data → Prop) extends Zero.Closed K H where
  four : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → H (Fall.four (Gate.pack j r p q))
  lower : ∀ {j r p q t}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → Short K t →
    t.2 < (Fall.four (Gate.pack j r p q)).2 → H q → H t → H (raise (Gate.pack j r p q) t)

theorem shape_closed (K : ℕ) : Closed K (Shape K true) :=
  ⟨closed K,fun a g _ l d => .four a g d l,fun a g _ l _ h d c => .lower a g d l c h⟩

theorem full (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreY K s.1 → H s) := by
  refine ⟨fun h s d _ => h s d,fun h s d => ?_⟩
  induction s using (measure width).wf.induction with
  | h s ih =>
    by_cases f : CoreY K s.1
    · exact h s d f
    by_cases a : Zero.CoreY K s.1
    · obtain ⟨j,r,p,b,g,m,n,e,_,k,u⟩ := reduce d a f
      have w := ih _ k m
      rcases u with o|⟨q,y,t,o,_,v⟩
      · rw [o,e];exact c.four b g m n w
      have l := ih _ v y
      have u : H (raise (slice s) q) := by rw [e] at t ⊢;exact c.lower b g m n y t w l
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

end R5Series.Figure.Gate.Fall
