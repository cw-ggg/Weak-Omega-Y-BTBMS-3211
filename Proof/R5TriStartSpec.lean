import YNext.Vertical
import IBLPShift.Seeds

namespace R5TriStart
open IBLP IBLP.Shift IBLP.WF030 YNext YNext.Band

/-- The six visible three-point rows in the first column. The star needs
no following sibling. The last ordinary group belongs to the limit. -/
structure BaseRows (K : ℕ) (X : Diagram) (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  quiet : ∀ i, i < 7 → (line X (f (2*i+1))).count ≤ 2
  bottom : (line X (f 2)).count ≤ 2
  blue : ∀ i, i < 6 → line X (f (2*i+4)) = three (f (2*i+2)) (f (2*i+3)) (f (2*i+4))
  room : ∀ i, i < 5 → f (2*i+4) + (K-1) < f (2*i+5)
  twigs : ∀ i, i < 5 → ∀ t, 0 < t → t < K →
    line X (f (2*i+4)+t) = quad (f (2*i+2)) (f (2*i+3)) (f (2*i+4)) (f (2*i+4)+t)

/-- Physical slots 1,2 through 9,10 name five leaves. 11,12 is the
limit and 13,14 the star. A source column can also use a hidden slot 15. -/
structure Seed (K : ℕ) (X : Diagram) (c : ℕ → ℕ → ℕ) : Prop where
  valid : Path D X
  base : BaseRows K X (c 0)
  chain : ∀ x, x < 23 → Track X (c x) 14
  link : ∀ x, x < 22 → Under X (c x 14) (c (x+1) 0) ∧ c x 14 < c (x+1) 0
  rows : ∀ x, x < 22 → ∀ i, 0 < i → i ≤ 14 → Vertical X (c x) (c (x+1)) i
  last : c 22 14 = X.length

end R5TriStart
