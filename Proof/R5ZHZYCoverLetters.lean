import R5ZHZYCoverBlocks
/-! 把附加检查提供的数码比较、相等与裸尾传给带继承名的价格字母。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYCover.Price
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WInternal R5WKeys R5WPrices R5WChart
variable {U A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder C] {d : TextOrder R H A} {p : Parts H A B}
  {m b : ℕ} {r : Old V} {k : Num V} {Y : Rows H}

/-- 数码层只需原比较程序和字面相等，使用实际旧记录自己的底址。 -/
structure Digits (R : RawModel (Tests V)) (H : HeadData V) (m b : ℕ) (r : Old V) (k : Num V) where
  high : List (Num V)
  once : high.Nodup
  quota : high.length ≤ m
  present : ∀ i ∈ high, i < k ∧ val R (col R H r) i = cap R (baseAt R H r) 1
  other : ∀ i < k, i ∉ high → Tests V (indexOf decoder.compare.program)
    (val R (col R H r) i) (cap R (baseAt R H r) 1)
  rest : high.length = m → ∃ tail : List (Num V), tail.Nodup ∧ tail.length ≤ b ∧
    (∀ i, i ∈ tail ↔ i < k ∧ ∀ j ∈ high, j < i) ∧ ∀ i ∈ tail, val R (col R H r) i = R.zero

variable (s : R5WPrices.Sound R decoder) (names : BareRun.Named H) (c : Complete R d p)
  (t : Trim d (pureZero s names) C)

include c in
theorem inheritLetters (a : Digits R H m b r k) (ordered : Ordered R H r)
    (logged : ∀ i < k, Logged R H r (val R (col R H r) i)) :
    Nonempty (Prefix m b (t.alpha.cap 1) (t.alpha.cap 0) (p.height r) k) := by
  have eq (i) (g : i ∈ a.high) : p.height r i = t.alpha.cap 1 := by
    rw [t.cap_eq,c.top,← cap_equal s names d r]
    change d.weight r (expr R (val R (col R H r) i)) = _
    rw [(a.present i g).2]
  have lt (i) (l : i < k) (g : i ∉ a.high) : p.height r i < t.alpha.cap 1 := by
    rw [t.cap_eq,c.top,← cap_equal s names d r]
    exact weight_lt s ordered d (logged i l) (cap_logged s r _) (a.other i l g)
  refine ⟨⟨?_,a.high,a.once,?_,a.quota,?_⟩⟩
  · intro i l
    by_cases g : i ∈ a.high
    · exact (eq i g).le
    exact (lt i l g).le
  · intro i
    exact ⟨fun g => ⟨(a.present i g).1,eq i g⟩,
      fun h => by_contra fun g => (lt i h.1 g).ne h.2⟩
  intro full
  obtain ⟨tail,once,bnd,hit,bare⟩ := a.rest full
  refine ⟨tail,once,bnd,hit,fun i g => ?_⟩
  rw [t.cap_eq,c.top,← cap_equal s names d r]
  change d.weight r (expr R (val R (col R H r) i)) = _
  rw [bare i g];rfl

include c in
theorem quota (physical : ∀ x : Y.Occ, R5WPrices.Physical R decoder H x.val.1)
    (length : ∀ x : Y.Occ, x.val.2 < lengthAt R H x.val.1)
    (bits : ∀ x : Y.Occ, Nonempty (Digits R H m b x.val.1 (R.S x.val.2))) :
    Quota (R := R) (Y := Y) (F := t.alpha) (P := p) m b := by
  intro x
  exact inheritLetters s names c t (Classical.choice (bits x)) (physical x).ordered
    (fun i l => (physical x).logged i (l.trans_le ((R5WBlocks.next R).mpr (length x))))
end R5ZHZYCover.Price
