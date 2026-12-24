import R5WLinkPricesGlyph
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WLinkPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WFreeze R5WLogic Classical
open R5WInternal R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder B]
  {x y : Old V} {v w i j t : Num V}

variable {R} {d : TextOrder R H A} {P : Parts H A B}
  (s : StrictMonoOn (lookup R H x) (used R H x)) (ok : Sound R D) (laws : R5WRender.Laws R D)
  (top : Complete R d P) (rules : ∀ i t x, Rule R i t x)

def Printed (R : RawModel (Tests V)) (d : TextOrder R H A) (x : Old V) (v : Num V) (a : A) :=
  R5WRender.Valid R H x v ∧ d.weight x (expr R v) = a

include s ok laws

theorem less {a b : A} (p : Printed R d x v a) (q : Printed R d x w b)
    (l : Tests V (indexOf D.compare.program) v w) : a < b := by
  rw [← p.2,← q.2]
  exact R5WRender.expr_lt laws ok s p.1 q.1 l

theorem read {a b : A} (p : Printed R d x v a) (q : Printed R d x w b) :
    Tests V (indexOf D.compare.program) v w ↔ a < b := by
  refine ⟨less s ok laws p q,fun h => ?_⟩
  rcases (laws v w R.zero).2.2.1 with l|rfl|l
  · exact l
  · exact (h.ne (p.2.symm.trans q.2)).elim
  exact (lt_asymm h (less s ok laws q p l)).elim

omit s ok laws
include top

theorem printed (sx : Support R H x) (l : i < lengthAt R H x) :
    Printed R d x (R5WPrices.val R (R5WPrices.col R H x) i) (P.height x i) := by
  rw [top.top]
  exact ⟨sx _ l,rfl⟩

include rules

theorem raised (sy : Support R H y) (l : i < lengthAt R H y)
    (a : origin R H y ≤ origin R H x) (cp : Copy R H x y (origin R H y)) :
    Printed R d x (raisedAt R (origin R H y) (origin R H x)
      (R5WPrices.val R (R5WPrices.col R H y) i)) (P.height y i) := by
  let v := R5WPrices.val R (R5WPrices.col R H y) i
  let w := raisedAt R (origin R H y) (origin R H x) v
  have f : R5WRender.Twin R (origin R H y) (origin R H x) (expr R v) (expr R w) := (rules _ _ v a).1
  have u := printed top sy l
  exact ⟨R5WRender.twin_valid cp u.1 f,(R5WRender.twin_weight (d := d) cp f).trans u.2⟩

omit rules
include s ok laws

theorem row (sx : Support R H x) : R5WPrices.Reads R D (R5WPrices.col R H x) (P.height x) (lengthAt R H x) :=
  fun _ a _ b => read s ok laws (printed top sx a) (printed top sx b)

include rules

theorem cross (sx : Support R H x) (sy : Support R H y)
    (a : origin R H y ≤ origin R H x) (cp : Copy R H x y (origin R H y))
    (l : i < lengthAt R H x) (b : j < lengthAt R H y) :
    Earlier R D (pack R (R5WPrices.col R H x) (R.S i) (origin R H x) (origin R H x))
      (pack R (R5WPrices.col R H y) (R.S j) (origin R H y) (origin R H x)) ↔
    Diff (R5WPrices.normal R D H P.height x (R.S i)) (R5WPrices.normal R D H P.height y (R.S j)) := by
  have px (u) (h : u < R.S i) := raised top rules (x := x) sx
    (((R5WBlocks.lt_next R).mp h).trans_lt l) le_rfl (fun _ _ _ => Iff.rfl)
  have py (u) (h : u < R.S j) := raised top rules sy (((R5WBlocks.lt_next R).mp h).trans_lt b) a cp
  refine (earlier_iff (u := P.height x) (v := P.height y) ?_ ?_).trans ?_
  · simp only [Letters,datum,stop,colAt,pack,R.left_pair,R.right_pair]
    exact fun _ h _ r => read s ok laws (px _ h) (py _ r)
  · simp only [Letters,datum,stop,colAt,pack,R.left_pair,R.right_pair]
    exact fun _ h _ r => read s ok laws (py _ h) (px _ r)
  simp only [coded,colAt,stop,pack,R.left_pair,R.right_pair];rfl
end
end R5WLinkPrices
