import R5WRebaseDecode
import R5WRebaseRows
import R5WReadBody

/-! The readback alphabet. Only closed keys and one-empty residuals of matching
open shapes are priced. An elevated first head carries the new name. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest R5WDescent
open OneY.PairPTO.ACA Second Function R5WRead R5WCode R5WInternal R5WPool R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WMixed (Shut Bare)
noncomputable section
variable {U K S L J : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder K] [LinearOrder L] {m : Nat} {D : Decoder m}
  {F : Fibre H K S} {C : Table (Old V) Unit L J}
  {tag : Old V → Label H} {flag : Old V → Bool} {a : O H}
  {x y : Old V} {z v f g B : Num V}

structure Point (a : O H) (tag : Old V → Label H) (flag : Old V → Bool) (z : Num V) (x : Old V) : Prop where
  shut : Shut R z ↔ tag x = ⊥
  bare : Bare R z ↔ flag x = false
  closed : tag x = ⊥ → flag x = false
  low : tag x ≤ ↑a
  high : flag x = true → tag x = ↑a

structure Price (D : Decoder m) (F : Fibre H K S) (C : Table (Old V) Unit L J)
    (tag : Old V → Label H) (flag : Old V → Bool) (z f v g B : Num V) (x y : Old V) : Prop where
  closed : tag x = ⊥ → tag y = ⊥ → (CleanLT R D z v ↔ C.key x < C.key y)
  residual : tag x ≠ ⊥ → tag y ≠ ⊥ → flag x = flag y → (PaidLT R D z f v g (R.S B) ↔ F.key x < F.key y)
  names : tag x ≠ ⊥ → tag y ≠ ⊥ → flag x = flag y →
    (tag x < tag y → F.key x < F.key y) ∧ (F.key x < F.key y → tag x ≤ tag y)

theorem letter_mixed (p : Point R a tag flag z x) (q : Point R a tag flag v y)
    (w : Price R D F C tag flag z f v g B x y) :
    Mixed R D z f v g (R.S B) ↔ letter F C tag flag x < letter F C tag flag y := by
  simp only [Mixed,p.shut,q.shut,p.bare,q.bare,R5WRead.letter,Prod.Lex.lt_iff,ofLex_toLex]
  by_cases hx : tag x = ⊥
  · by_cases hy : tag y = ⊥
    · simp [hx,hy,p.closed hx,q.closed hy,w.closed hx hy]
    simp [hx,hy,bot_lt_iff_ne_bot.mpr hy]
  by_cases hy : tag y = ⊥
  · simp [hx,hy]
  by_cases e : flag x = flag y
  · have t := w.names hx hy e
    have eq : (tag x < tag y ∨ tag x = tag y ∧ F.key x < F.key y) ↔ F.key x < F.key y := by
      exact ⟨fun h => h.elim t.1 And.right,fun h => (t.2 h).lt_or_eq.imp_right fun u => ⟨u,h⟩⟩
    simp [hx,hy,e,w.residual hx hy e,eq]
  cases b : flag x <;> cases c : flag y
  · exact (e (b.trans c.symm)).elim
  · have l : tag x ≤ tag y := q.high c ▸ p.low
    simp [hx,hy,← le_iff_lt_or_eq,l]
  · have l : tag y ≤ tag x := p.high b ▸ q.low
    simp [hx,hy,l.not_gt]
  exact (e (b.trans c.symm)).elim

variable {d : Num V → Num V} {kid : Old V → Num V → Old V} {ok : Old V → Prop}
  {Z : Old V → K} {r s : Old V} {i j : Num V} {addr : Old V → Num V}

abbrev atKid (addr : Old V → Num V) (x : Old V) (i : Num V) := childSite R (addr x) i

structure Prices (D : Decoder m) (F : Fibre H K S) (C : Table (Old V) Unit L J)
    (a : O H) (tag : Old V → Label H) (flag : Old V → Bool) (addr : Old V → Num V)
    (ok : Old V → Prop) (kid : Old V → Num V → Old V) (Z : Old V → K) : Prop where
  point : ∀ r, ok r → ∀ i, i < count R (addr r) → Point R a tag flag (atKid R addr r i) (kid r i)
  single : ∀ r, ok r → ∀ i j, i < count R (addr r) → j < count R (addr r) →
    ∃ f B, Cap R (addr r) f B ∧ Increasing R (addr r) f ∧
      Price R D F C tag flag (atKid R addr r i) f (atKid R addr r j) f B (kid r i) (kid r j)
  pair : ∀ s r, ok s → ok r → ∃ f g B, Cap R (addr s) f B ∧ Cap R (addr r) g B ∧
    (Z s < Z r → BodyLT R D (addr s) f (addr r) g B) ∧
    ∀ j, j < count R (addr s) → j < count R (addr r) →
      Price R D F C tag flag (atKid R addr s j) f (atKid R addr r j) g B (kid s j) (kid r j) ∧
      Price R D F C tag flag (atKid R addr r j) g (atKid R addr s j) f B (kid r j) (kid s j)

theorem Prices.reads (w : Prices R D F C a tag flag addr ok kid Z) (dec : Decodes R D d)
    (real : ∀ x, ok x → Covered R d (addr x)) :
    R5WRebase.Reads R D addr ok (fun r j => R5WRead.letter F C tag flag (kid r j)) Z := by
  constructor
  · intro r h i j hi hj
    obtain ⟨f,B,c,t,e⟩ := w.single r h i j hi hj
    exact ⟨f,B,c,t,(dec _ f _ f B (real r h) (real r h) c c i j hi hj).trans
      (letter_mixed R (w.point r h i hi) (w.point r h j hj) e)⟩
  intro s r b h
  obtain ⟨f,g,B,c,t,u,e⟩ := w.pair s r b h
  refine ⟨f,g,B,c,t,u,fun j l m => ?_⟩
  obtain ⟨left,right⟩ := e j l m
  have p := w.point s b j l
  have q := w.point r h j m
  exact ⟨(dec _ _ _ _ _ (real s b) (real r h) c t j j l m).trans (letter_mixed R p q left),
    (dec _ _ _ _ _ (real r h) (real s b) t c j j m l).trans (letter_mixed R q p right)⟩
end
end R5WRebase
