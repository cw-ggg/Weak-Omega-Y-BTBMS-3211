import R5WPricesCheck

set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {m : ℕ} {D : R5WCode.Decoder m}
  [LinearOrder A] [LinearOrder C] [LinearOrder B] {d : TextOrder R H A} {p : Parts H A B}
  (s : Sound R D) (c : Complete R d p) {r : Old V} {u v i j : Num V}

abbrev baseAt (R : RawModel (Tests V)) (H : HeadData V) (r : Old V) := phys R (address R H r)

def TokenOK (R : RawModel (Tests V)) (H : HeadData V) (r : Old V) (w : Num V) :=
  if R.left w = R.S R.one then baseAt R H r < R.right w ∨ ∃ a, named R H r (R.right w) a
  else R.right w = R.zero

def Logged (R : RawModel (Tests V)) (H : HeadData V) (r : Old V) (x : Num V) :=
  ∀ k < len R (expr R x), TokenOK R H r (get R (expr R x) k)

def Ordered (R : RawModel (Tests V)) (H : HeadData V) (r : Old V) :=
  StrictMonoOn (lookup R H r) (used R H r)

include s in
theorem move_up {t : Num V} (h : t < j) (l : i < j) : gap R i t < gap R j t := by
  have e := (s.check j t).2.2.1 h
  apply (R5WBlocks.shift_strict R t).lt_iff_lt.mp
  rw [e]
  by_cases k : t < i
  · rw [(s.check i t).2.2.1 k];exact l
  rw [gap,((s.base i t).2.2.2.2.mp (le_of_not_gt k)),R5WInternal.add,PA.Arithmetic.add_zero];exact h

variable (o : Ordered R H r)
include s o in
theorem glyph_lt (a : TokenOK R H r u) (b : TokenOK R H r v) (l : smaller R u v) :
    glyph R H r u < glyph R H r v := by
  apply Prod.Lex.lt_iff.mpr
  rcases l with h|⟨e,h⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inl h))
  unfold TokenOK at a b
  rw [e] at a
  split at a <;> rename_i g
  · rw [if_pos g] at b
    by_cases t : baseAt R H r < R.right v
    · exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨e,move_up s t h⟩))
    obtain ⟨x,f⟩ := a.resolve_left fun w => t (w.trans h)
    obtain ⟨y,q⟩ := b.resolve_left t
    have p := o (show used R H r (R.right u) from .inr ⟨_,f⟩) (.inr ⟨_,q⟩) h
    refine .inr ⟨?_,?_⟩
    · have k := (s.base _ _).2.2.2.2.mp (le_of_not_gt t)
      have l := (s.base _ _).2.2.2.2.mp (h.le.trans (le_of_not_gt t))
      unfold baseAt at k l;simp only [glyph,ofLex_toLex];rw [e,k,l]
    change ink R H r (R.right u) < ink R H r (R.right v)
    obtain ⟨i,eq,t⟩ := f
    obtain ⟨j,ej,w⟩ := q
    rw [eq,ej,here R t,here R w] at p
    rw [ink_eq R (r := r) (v := R.right u) (a := x) ⟨i,eq.symm,t⟩,
      ink_eq R (r := r) (v := R.right v) (a := y) ⟨j,ej.symm,w⟩]
    exact WithBot.coe_lt_coe.mp p
  rw [if_neg g] at b
  exact (h.ne (a.trans b.symm)).elim

include s o in
theorem weight_lt (d : TextOrder R H A) (a : Logged R H r i) (b : Logged R H r j)
    (l : Tests V (indexOf D.compare.program) i j) : d.weight r (expr R i) < d.weight r (expr R j) := by
  obtain ⟨k,t,g,p⟩ := (s.base i j).1.1 l
  apply (d.cmp ..).mpr
  refine ⟨k,fun u h => ?_,?_⟩
  · have q := h.trans_le (p.elim Eq.le fun w => w.1.le)
    rw [text,text,if_pos q,if_pos (h.trans t),g _ h]
  rw [text,text,if_pos t]
  rcases p with e|⟨e,f⟩
  · rw [if_neg e.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos e];exact WithBot.coe_lt_coe.mpr (glyph_lt s o (a _ e) (b _ t) f)

include s o c in
theorem read (h : ∀ i < u, Logged R H r (val R (col R H r) i)) :
    R5WPrices.Reads R D (col R H r) (p.height r) u := by
  intro i a j b
  rw [c.top]
  refine ⟨weight_lt s o d (h i a) (h j b),fun l => ?_⟩
  change d.weight r (expr R (val R (col R H r) i)) < d.weight r (expr R (val R (col R H r) j)) at l
  rcases (s.check (val R (col R H r) i) (val R (col R H r) j)).2.2.2 with g|g|g
  · exact g
  · rw [g] at l;exact l.false.elim
  exact (l.not_ge (weight_lt s o d (h j b) (h i a) g).le).elim
end
end R5WPrices
