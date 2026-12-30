import R5SeriesFigureCycleCore

/-! 两级迭代、局部幂和加法封闭时，全体正指标的覆盖等价于余类的覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Series.Figure.Gate.Cycle
open Side (weak)
open BTBMS (Forest)
open Fall (four raise)
variable {K j r i n : ℕ} {p q s t : Data} {H : Data → Prop}

structure Closed (K : ℕ) (H : Data → Prop) extends Zero.Closed K H where
  high : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → ¬ Tight j r (Gate.pack j r p q) →
    H (crest (Gate.pack j r p q))
  row : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → ∀ n m, H (point (Gate.pack j r p q) n m)
  lower : ∀ {j r n m p q t}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → Short K t →
    t.2 < (four (point (Gate.pack j r p q) n m)).2 → H q → H t → H (raise (point (Gate.pack j r p q) n m) t)

theorem Closed.previous (c : Closed K H) : Wave.Closed K H := by
  refine ⟨c.toClosed,?_,fun a g d l h n => c.row a g d l h 0 n,?_⟩
  · intro j r p q a g d l h
    have k := c.row a g d l h 1 0
    rw [first,iterate_one] at k;exact k
  intro j r n p q t a g d l e u h k;exact c.lower (n:=0) (m:=n) a g d l e u h k

theorem shape_closed (K : ℕ) : Closed K (Shape K true) := by
  refine ⟨⟨fun g => .base (.good g),fun _ _ f a b => .plus a b f,?_⟩,
    fun a g _ l d v => .high a g d l v,fun a g _ l d n m => .row a g d l n m,fun a g _ l _ h d e => .lower a g d l e h⟩
  intro j r p q w _ l d
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact .power w d l
  exact .port w g d l

theorem reduce (a : Short K s) (c : Zero.CoreY K s.1) (h : ¬ CoreY K s.1) :
    ∃ j r p, Roof K j r p ∧ 0 < r ∧ Short K (body s) ∧ (body s).2 < p.2 ∧
      slice s = pack j r p (body s) ∧ (body s).1.length < s.1.length ∧ width (body s) < width s ∧
      Image K true (slice s) s ∧ (s = crest (slice s) → ¬Tight j r (slice s)) ∧
      (∀ n m, Short K (restore true s) → (restore true s).2 < (four (point (slice s) n m)).2 →
        s = raise (point (slice s) n m) (restore true s) →
        (restore true s).1.length < s.1.length ∧ width (restore true s) < width s) := by
  have m := not_and.mp h c
  obtain ⟨j,r,p,w,g,k,l⟩ := Fall.above a c (not_or.mp m).1
  obtain ⟨d,f,y,b,u⟩ := Fall.index a.1 w g
  have v : s.2 ≤ (crest (slice s)).2 := by
    apply (compare k (.inr a.1)).mp;rw [crest_word];exact le_of_not_gt (not_or.mp m).2
  refine ⟨_,_,_,k.roof,g,d,f,y,b,u,(raised_iff k a.1 l.le v).mpr c.1,?_,?_⟩
  · exact fun e => possible k (.inr a.1) (congrArg Prod.snd e)
  exact fun _ _ t x e => index_sizes k t x e

theorem full (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreY K s.1 → H s) := by
  refine ⟨fun h s d _ => h s d,fun h s d => ?_⟩
  induction s using (measure width).wf.induction with
  | h s ih =>
    by_cases f : CoreY K s.1
    · exact h s d f
    by_cases z : Zero.CoreY K s.1
    · obtain ⟨_,_,_,w,g,b,l,v,_,k,i,m,u⟩ := reduce d z f
      have q := ih _ k b
      rcases i with y|⟨n,t,_,_,_,_,y|⟨a,x,y⟩⟩
      · have o := m y;rw [v] at o;rw [y,v];exact c.high w g b l q o
      · rw [y,v];exact c.row w g b l q _ _
      have r := ih _ (u _ _ a x y).2 a
      rw [v] at x y;rw [y];exact c.lower w g b l a x q r
    rcases Zero.reduced d z with g|⟨_,_,_,q,w,b,l,rfl,_,k⟩|⟨p,q,u,v,fit,rfl,_,_,i,j⟩
    · exact c.good g
    · exact c.pack w b l (ih q k b)
    exact c.plus u v fit (ih p i u) (ih q j v)
theorem fullB (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreB K s.2 → H s) := by
  rw [full c];exact forall_congr' (fun _ => forall_congr' (fun d => imp_congr_left (test d)))

theorem total (K : ℕ) : (∀ s, Short K s → Shape K true s) ↔
    (∀ v : List ℕ, (∃ x, Short K (v,x)) → CoreY K v → (weak.inner K v).isSome) := by
  rw [full (shape_closed K)]
  constructor
  · rintro h v ⟨x,a⟩ d;exact (weak_success a).mpr (h _ a d)
  intro h s a c;exact (weak_success a).mp (h s.1 ⟨_,a⟩ c)

theorem totalB (K : ℕ) : (∀ s, Short K s → Shape K true s) ↔
    (∀ x : Forest, (∃ v, Short K (v,x)) → CoreB K x → (Side.ordinary.inner K x).isSome) := by
  rw [fullB (shape_closed K)]
  constructor
  · rintro h x ⟨v,a⟩ c;exact (ordinary_success a).mpr (h _ a c)
  intro h s a c;exact (ordinary_success a).mp (h s.2 ⟨_,a⟩ c)

end R5Series.Figure.Gate.Cycle
