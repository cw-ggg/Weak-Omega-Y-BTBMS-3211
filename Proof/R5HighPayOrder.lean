import R5HighPayChoose

/-! 事件只需嵌入旧序数的有限字典积。无须以码之间的成员关系实现先后。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HullTriangle HeadClock R5WDescent BoundedDef R4Forest Fusion
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {C : Events V E} {d : E → Num V → Old V}

structure Clock (H : HeadData V) (C : Events V E) (n : ℕ) where
  key : E → Fin n → O H
  read : ∀ i, Eval V {C.code} mark (fun e => key e i)
  order : StrictMono (fun e => toLex (key e))

variable {n : ℕ} (m : Clock H C n)

include m in
theorem Clock.minimum {P : E → Prop} (p : Def V {C.code} P) (non : ∃ e, P e) :
    ∃ e, P e ∧ ∀ t, P t → e ≤ t := by
  have go (l : ℕ) (b : l ≤ n) :
      ∃ Q : E → Prop, Def V {C.code} Q ∧ (∃ e, Q e) ∧ (∀ e, Q e → P e) ∧
        ∀ e, Q e → ∀ t, P t →
          ((∀ j : Fin n, j.val < l → m.key t j = m.key e j) → Q t) ∧
          ∀ i : Fin n, i.val < l → (∀ j, j < i → m.key t j = m.key e j) →
            m.key e i ≤ m.key t i := by
    induction l with
    | zero => exact ⟨P,p,non,fun _ h => h,fun _ _ _ h => ⟨fun _ => h,
        fun _ lt => (Nat.not_lt_zero _ lt).elim⟩⟩
    | succ l ih =>
      obtain ⟨Q,q,w,sub,minQ⟩ := ih (by omega)
      let j : Fin n := ⟨l,b⟩
      obtain ⟨x,hx,minx⟩ := leastValue (C:=C) q w (m.read j)
      have eq : Def V {C.code} (fun e => m.key e j = m.key x j) := by
        apply Def.comp (m.read j) (fun e => (e,m.key x j))
        rintro _ (rfl|⟨⟨u,hu⟩,rfl⟩)
        · exact Term.const (mark (m.key x j))
        obtain rfl : u = C.code := hu
        exact .inl rfl
      refine ⟨_,q.and eq,⟨x,hx,rfl⟩,fun _ h => sub _ h.1,?_⟩
      intro e he t pt
      obtain ⟨agree,low⟩ := minQ e he.1 t pt
      refine ⟨fun same => ⟨agree (fun u lt => same u (Nat.lt_succ_of_lt lt)),
        (same j (Nat.lt_succ_self l)).trans he.2⟩,?_⟩
      intro i il prev
      rcases (Nat.lt_succ_iff.mp il).eq_or_lt with ie|lt
      · obtain rfl : i = j := Fin.ext ie
        exact he.2.le.trans (minx t (agree prev))
      exact low i lt prev
  obtain ⟨Q,_,⟨e,he⟩,sub,h⟩ := go n le_rfl
  refine ⟨e,sub _ he,fun t pt => le_of_not_gt fun l => ?_⟩
  obtain ⟨i,before,lt⟩ := m.order l
  exact ((h e he t pt).2 i i.isLt before).not_gt lt

include m in
theorem Clock.induction {P : E → Prop} (p : Def V {C.code} P)
    (step : ∀ t, (∀ g, g < t → P g) → P t) : ∀ t, P t := by
  intro t
  by_contra bad
  obtain ⟨u,h,least⟩ := m.minimum p.neg ⟨t,bad⟩
  exact h (step u fun g l => Classical.byContradiction fun a => (least g a).not_gt l)

theorem prior (C : Events V E) (h : E) : Def V {C.code} (fun g => g < h) :=
  (C.le (g := fun _ => h) (h := id) (Term.const (C.code h)) (.inl rfl : Term {C.code} C.code)).neg.congr fun _ => not_le

theorem before (H : HeadData V) (w : Readable C d) (h : E) :
    ∃ B : Events V (Set.Iio h), Readable B (fun g => d g.val) := by
  obtain ⟨b,sub,eq⟩ := (prior C h).separate H C.bound (fun g => (C.cover _).mpr ⟨g,rfl⟩)
  let c := fun g : Set.Iio h => C.code g.val
  have cover (u) : Mem V u b ↔ ∃ g, c g = u := by
    constructor
    · intro t
      obtain ⟨g,rfl⟩ := (C.cover _).mp (sub _ t)
      exact ⟨⟨g,(eq g).mp t⟩,rfl⟩
    rintro ⟨g,rfl⟩
    exact (eq _).mpr g.property
  have t : Term {c} c := .inl rfl
  exact ⟨⟨c,b,cover,C.le (g := fun z : Set.Iio h × Set.Iio h => z.1.val) (h := fun z => z.2.val)
    (t.fst c) (Term.snd _ _)⟩,w.read (g := fun z : Set.Iio h × Num V => z.1.val)
    (n := Prod.snd) (t.fst nat) (Term.snd _ _)⟩

#print axioms Clock.induction
end R5HighPay
