import YNext.WarpFace
import YNext.Paths

/-! Local form of simultaneous growth without a global target warp. -/
namespace R5TriCells
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext YNext.Tower
variable {k : Block} {a b v i j n : ℕ}

def gap (k : Block) (a b : ℕ) := (inner (out k) (k.φ a) (k.φ b)).length
def Arc (k : Block) (a b : ℕ) := pathAt (k.φ a) (inner (out k) (k.φ a) (k.φ b)) (k.φ b)

theorem Arc.start : Arc k a b 0 = k.φ a := pathZero
theorem Arc.stop : Arc k a b (gap k a b + 1) = k.φ b := pathEnd

theorem Arc.stretch {w : Warp} {f F : Sizes} (s : Stretch k w f F n) (l : i < n) :
    gap k (f i) (f (i+1)) = w.inc i ∧
    ∀ j, j ≤ w.inc i + 1 → Arc k (f i) (f (i+1)) j = F (w i+j) :=
  ⟨s.inner_len l,fun _ e => s.inner_val l e⟩

theorem Arc.track (h : Under (out k) (k.φ a) (k.φ b)) (l : k.φ a < k.φ b) :
    Track (out k) (Arc k a b) (gap k a b+1) :=
  ⟨fun _ e => (h.road l).each (Nat.le_of_lt_succ e)⟩

theorem Arc.thin (h : Qedge (out k) (k.φ a) (k.φ b)) :
    gap k a b = 0 ∧ Arc k a b 1 = k.φ b := by
  have e : gap k a b = 0 := by rw [gap,h.inner];rfl
  exact ⟨e,by simpa only [e] using (Arc.stop (k:=k) (a:=a) (b:=b))⟩

theorem Arc.consecutive (h : Inserted (out k) (k.φ a) n (k.φ b)) (l : j ≤ gap k a b) :
    Arc k a b j = k.φ a + j := by
  have e : gap k a b = n := h.length
  let f := fun t => if t ≤ n then k.φ a + t else k.φ b
  have tr : Track (out k) f (n+1) := by
    constructor
    intro i hi
    unfold f
    rw [if_pos (by omega : i≤n)]
    split
    · exact h.track.edge _ (by omega)
    · have z : i=n := by omega
      rw [z];exact h.last
  have q := (YNext.Band.point_of tr (Nat.succ_pos n) le_rfl).2 j (by omega)
  simpa only [Arc,f,if_pos (Nat.zero_le _),if_neg (Nat.not_succ_le_self n), Nat.zero_add,
    Nat.add_zero,if_pos (l.trans_eq e)] using q

/-- Each member contains all expanded old cells and the required central prefix. -/
structure Member (k : Block) (v j : ℕ) (r : Line) : Prop where
  large : 1 < r.period
  head : r.minPt = k.φ (k.row v).minPt
  pivot : r.pivot = Arc k (k.row v).pivot (k.row v).center j
  center : r.center = Arc k (k.row v).pivot (k.row v).center (j+1)
  old : ∀ ⦃a b p i⦄, Cell (k.row v) a b p → i ≤ gap k a b →
    Cell r (Arc k a b i) (Arc k a b (i+1)) (k.φ p+i)
  fresh : ∀ i, i<j → Cell r (Arc k (k.row v).pivot (k.row v).center i)
    (Arc k (k.row v).pivot (k.row v).center (i+1)) (k.φ v+i)

theorem Member.thin {r : Line} {p : ℕ} (m : Member k v j r)
    (c : Cell (k.row v) a b p) (h : Qedge (out k) (k.φ a) (k.φ b)) :
    Cell r (k.φ a) (k.φ b) (k.φ p) := by
  simpa only [Arc.start,(Arc.thin h).2,Nat.add_zero] using m.old c (Nat.zero_le _)

theorem grow (h : AtBlock k) (p : k.InScan v (k.row v))
    (l : j ≤ gap k (k.row v).pivot (k.row v).center) :
    Member k v j (line (out k) (k.φ v+j)) := by
  have eq := h.pad_eq p.lo p.hi
  rw [if_neg p.shape.large.ne'] at eq
  have t : j ≤ (k.pad v).length := by rw [eq];exact l
  have side (i : ℕ) : k.side v i = Arc k (k.row v).pivot (k.row v).center i := by
    rw [Block.side,eq];rfl
  obtain ⟨piv,cen,low,_,old,fresh⟩ := h.family_growth p t
  refine ⟨?_,low,piv.trans (side _),cen.trans (side _),?_,?_⟩
  · have fd := h.actual_family p.lo p.hi (h.compatible p).largeOut
    rw [h.at_out p.lo p.hi t,(fd.parts t).1]
    have := fd.size
    omega
  · intro a b q i c e
    have w := h.mapped_column p c (j:=i) (by rw [Exact.fill h p c];exact e)
    rw [Exact.fill h p c] at w
    exact old _ _ _ w
  intro i e
  rw [←side,←side]
  exact fresh i e

end R5TriCells
