import R5SeriesFigureArchCore

/-! 对全部正指标的覆盖等价于覆盖余类，路径中每个递归指标在两侧都变短。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open BTBMS (Forest)
open Side (weak)
open Fall (raise)
variable {H : Data → Prop}

structure Closed (K : ℕ) (H : Data → Prop) extends Zero.Closed K H where
  high : ∀ {j r p q}, Roof K j r p → 0 < r → Short K q → q.2 < p.2 → H q → ¬ Near j r p →
    H (peak (Gate.pack j r p q))
  point : ∀ {j r p q ls z}, Seat K j r p q ls z → H q → (∀ c ∈ ls, H c) → ∀ n, H (row z n)
  lower : ∀ {j r n p q ls z c}, Seat K j r p q ls z → H q → (∀ a ∈ ls, H a) → Short K c →
    c.2 < (four (row z n)).2 → H c → H (raise (row z n) c)

theorem shape_closed (K : ℕ) : Closed K (Shape K true) := by
  refine ⟨⟨fun g => .base (.good g),fun _ _ f a b => .plus a b f,?_⟩,
    fun a g _ l d v => .high a g d l v,fun v d f n => .point v d f n,fun v d f _ l k => .lower v d f k l⟩
  intro j r p q w _ l d
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact .power w d l
  exact .port w g d l

theorem reduce (a : Short K s) (c : Zero.CoreY K s.1) (h : ¬ CoreY K s.1) :
    ∃ j r p, Roof K j r p ∧ 0 < r ∧ Short K (body s) ∧ (body s).2 < p.2 ∧
      slice s = pack j r p (body s) ∧ (body s).1.length < s.1.length ∧ width (body s) < width s ∧
      Image K true j r p (body s) s ∧ (s = peak (pack j r p (body s)) → ¬Near j r p) := by
  have m := not_and.mp h c
  obtain ⟨j,r,p,w,g,k,l⟩ := Fall.above a c (not_or.mp m).1
  obtain ⟨d,f,y,b,u⟩ := Fall.index a.1 w g
  have v : s.2 ≤ (peak (slice s)).2 := (compare k (.inr a.1)).mp (le_of_not_gt (not_or.mp m).2)
  rw [y] at k l v
  exact ⟨_,_,_,k.roof,g,d,f,y,b,u,(raised_iff k.roof g d f a.1 l.le v).mpr c.1,
    fun e => possible k (.inr a.1) (congrArg Prod.snd e)⟩

theorem full (c : Closed K H) : (∀ s, Short K s → H s) ↔ (∀ s, Short K s → CoreY K s.1 → H s) := by
  refine ⟨fun h s d _ => h s d,fun h s d => ?_⟩
  induction s using (measure width).wf.induction with
  | h s ih =>
    by_cases f : CoreY K s.1
    · exact h s d f
    by_cases z : Zero.CoreY K s.1
    · obtain ⟨_,_,_,w,g,b,l,_,_,k,i,m⟩ := reduce d z f
      have q := ih _ k b
      rcases i with y|⟨ls,z,n,v,y|⟨p,a,x,y⟩⟩
      · have o := m y
        have a0 := c.high w g b l q o;rw [← y] at a0;exact a0
      · have u := v.at_row n
        rw [← y] at u
        have a0 := c.point v q (fun a h0 => ih a (u.all_smaller a h0).2 (v.mem a h0)) n
        rw [← y] at a0;exact a0
      have u := v.at_project true a.1 x
      have j0 := (v.sizes true a.1 x).2.2.2
      rw [← y] at u j0
      have a0 := c.lower v q (fun a h0 => ih a (u.all_smaller a h0).2 (v.mem a h0)) a x (ih p j0 a)
      exact (congrArg H y).mpr a0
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

end R5Series.Figure.Gate.Arch
