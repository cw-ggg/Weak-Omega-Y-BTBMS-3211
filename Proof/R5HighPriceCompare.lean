import R5HighPriceBands
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices R5WRegister R5WBlocks Classical
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d K n : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C}

/-- 一位的秩只须覆盖实际使用的段。 -/
structure Ranks (H : HeadData V) (C : Type) [LinearOrder C] (K : ℕ) where
  dom : Fin (K+1) → (Num V → WithBot C) → Prop
  rank : Fin (K+1) → (Num V → WithBot C) → HeadClock.O H
  strict : ∀ a u v, dom a u → dom a v → Diff u v → rank a u < rank a v

namespace Table
variable {T : Table R D P F K n} {x y : Old V} {i j : Num V}

theorem Row.split (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (lt : Diff (T.full x i) (T.full y j)) :
    T.sheet x i < T.sheet y j ∨ T.sheet x i = T.sheet y j ∧
      ∃ a, (∀ b < a, T.segment x i b = T.segment y j b) ∧
        Diff (T.segment x i a) (T.segment y j a) := by
  obtain ⟨s,e,f⟩ := lt
  obtain ⟨low,high⟩ := g.bound r (ne_bot_of_gt f)
  rcases high.eq_or_lt with t|t
  · left
    rw [Fin.lt_def,← T.numStrict.lt_iff_lt,h.sheet_eq l,g.sheet_eq r]
    exact (le_of_not_gt fun u => (f.trans_eq t).ne ((h.top l _).mp u)).trans_lt ((g.top r _).mpr t)
  have eq := (Alphabet.common (h.start l K) (g.start r K) e (f.trans t) t).1
  right
  refine ⟨Fin.ext (T.numStrict.injective ((h.sheet_eq l).trans (eq.trans (g.sheet_eq r).symm))),?_⟩
  obtain ⟨d,m,p,q⟩ := Alphabet.band low t
  let a : Fin (K+1) := ⟨K-d,by omega⟩
  have w : K-a.val = d := by dsimp [a]; omega
  refine ⟨a,fun b v => ?_,?_⟩
  · have z := q.trans_le (F.lt.monotone (show d+1 ≤ K-b.val by change b.val < a.val at v;omega))
    exact Alphabet.earlier R (h.start l _) (g.start r _) (h.prefix l).anti (g.prefix r).anti e (f.trans z) z
  unfold segment
  rw [w]
  exact Alphabet.pivot R (h.start l d) (g.start r d) e f p q

theorem Row.same (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (eq : T.full x i = T.full y j) : T.sheet x i = T.sheet y j ∧ T.segment x i = T.segment y j := by
  have startEq (b) : T.start x i b = T.start y j b := by
    have w := h.start l b
    rw [eq] at w
    exact le_antisymm (le_of_not_gt fun a => ((g.start r b _).mpr ((w _).mp a)).false)
      (le_of_not_gt fun a => ((w _).mpr ((g.start r b _).mp a)).false)
  refine ⟨Fin.ext (T.numStrict.injective ((h.sheet_eq l).trans ((startEq K).trans (g.sheet_eq r).symm))),?_⟩
  funext a
  unfold segment
  rw [eq,startEq]

variable (T) (z : Ranks H C K)

def covered (x : Old V) (i : Num V) := ∀ a, z.dom a (T.segment x i a)

def price (x : Old V) (i : Num V) : R5HighPay.Price H (n+1) K :=
  toLex (T.sheet x i,toLex (fun a => z.rank a (T.segment x i a)))

variable {T z}

theorem Row.rise (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (c : T.covered z x i) (b : T.covered z y j) (lt : Diff (T.full x i) (T.full y j)) :
    T.price z x i < T.price z y j := by
  rcases h.split g l r lt with w|⟨w,a,e,p⟩
  · exact Prod.Lex.left _ _ w
  unfold price
  rw [w]
  exact Prod.Lex.right _ ⟨a,fun v m => congrArg (z.rank v) (e v m),z.strict a _ _ (c a) (b a) p⟩

theorem Row.price_lt (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (c : T.covered z x i) (b : T.covered z y j) :
    T.price z x i < T.price z y j ↔ Diff (T.full x i) (T.full y j) := by
  refine ⟨fun lt => ?_,h.rise g l r c b⟩
  rcases tri R D T.names P x y (R.S i) (R.S j) with w|e|w
  · exact w
  · obtain ⟨u,v⟩ := h.same g l r e
    exact (lt.ne (by unfold price; rw [u,v])).elim
  exact (lt.asymm (g.rise h r l b c w)).elim

theorem Row.price_eq (h : T.Row x) (g : T.Row y) (l : i < T.len x) (r : j < T.len y)
    (c : T.covered z x i) (b : T.covered z y j) :
    T.price z x i = T.price z y j ↔ T.full x i = T.full y j := by
  constructor
  · intro e
    rcases tri R D T.names P x y (R.S i) (R.S j) with w|u|w
    · exact ((h.rise g l r c b w).ne e).elim
    · exact u
    exact ((g.rise h r l b c w).ne e.symm).elim
  intro e
  obtain ⟨u,v⟩ := h.same g l r e
  unfold price
  rw [u,v]

end Table
end
end R5HighPrice
