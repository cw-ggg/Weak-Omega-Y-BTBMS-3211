import R5SeriesFigureZeroCore

/-! 对任意含双裸头并对两种代换与加法封闭的关系，高位全部正指标互译只剩独立语法判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate.Zero
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data} {H : Data → Prop}

structure Closed (K : ℕ) (H : Data → Prop) : Prop where
  good : ∀ {p}, Good K p → H p
  plus : ∀ {p q}, Short K p → Short K q → Fits p q → H p → H q → H (add p q)
  pack : ∀ {j r p q}, Roof K j r p → Short K q → q.2 < p.2 → H q → H (Gate.pack j r p q)

theorem closed (K : ℕ) : Closed K (Form K) := by
  refine ⟨Form.good,fun _ _ f a b => .plus a b f,?_⟩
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
    rcases reduced d f with g|⟨_,_,_,q,w,b,l,rfl,_,k⟩|⟨p,q,u,v,z,rfl,_,_,i,j⟩
    · exact c.good g
    · exact c.pack w b l (ih q k b)
    exact c.plus u v z (ih p i u) (ih q j v)

theorem fullB (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreB K s.2 → H s) := by
  rw [full c];exact forall_congr' (fun _ => forall_congr' (fun d => imp_congr_left (test d)))

theorem weak_success (a : Short K s) : (weak.inner K s.1).isSome ↔ Form K s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(weak.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (weak.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext t ((b.short.1.equal a.1).mp t)
  exact k ▸ b

theorem ordinary_success (a : Short K s) : (ordinary.inner K s.2).isSome ↔ Form K s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(ordinary.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (ordinary.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext ((b.short.1.equal a.1).mpr t) t
  exact k ▸ b

theorem total (K : ℕ) : (∀ s, Short K s → Form K s) ↔
    (∀ v : List ℕ, (∃ x, Short K (v,x)) → CoreY K v → (weak.inner K v).isSome) := by
  rw [full (closed K)]
  constructor
  · rintro h v ⟨x,a⟩ d;exact (weak_success a).mpr (h _ a d)
  intro h s a c;exact (weak_success a).mp (h s.1 ⟨_,a⟩ c)

theorem totalB (K : ℕ) : (∀ s, Short K s → Form K s) ↔
    (∀ x : Forest, (∃ v, Short K (v,x)) → CoreB K x → (ordinary.inner K x).isSome) := by
  rw [fullB (closed K)]
  constructor
  · rintro h x ⟨v,a⟩ c;exact (ordinary_success a).mpr (h _ a c)
  intro h s a c;exact (ordinary_success a).mp (h s.2 ⟨_,a⟩ c)

end R5Series.Figure.Gate.Zero
