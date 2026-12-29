import R5TriAbsorbSegments
import R5TriFrameChain

/-! Rank and predecessor in a finite ordered partition of a column. -/
namespace R5TriMarks
open OmegaY YNext.TreeBook R5TriFrame
open scoped Classical
noncomputable section
variable {F H : Frame} {c x : ℕ} {s t u r : Row} (S : Segments F H c)

def pieces (x : ℕ) (s : Row) := (H.leaves x).filter (S.child x s)

def index (x : ℕ) (s t : Row) := ((pieces S x s).filter (· < t)).card

def growth (x : ℕ) (s : Row) := 2 * index S x s (S.last x s)

theorem mem_pieces (e : In F x s) : t ∈ pieces S x s ↔ S.child x s t :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨S.leaf e h,h⟩⟩

theorem index_first (x : ℕ) (s : Row) : index S x s (S.first x s) = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t h
  obtain ⟨ht,l⟩ := Finset.mem_filter.mp h
  exact l.not_ge (S.bounds (Finset.mem_filter.mp ht).2).1

theorem growth_eq (e : In F x s) : growth S x s = 2 * ((pieces S x s).card - 1) := by
  have eq : (pieces S x s).filter (· < S.last x s) = (pieces S x s).erase (S.last x s) := by
    ext t
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.ne,h.1⟩,fun h => ⟨h.2,lt_of_le_of_ne
      (S.bounds ((mem_pieces S e).mp h.2)).2 h.1⟩⟩
  rw [growth,index,eq,Finset.card_erase_of_mem ((mem_pieces S e).mpr (S.finish x s))]

theorem index_strict (e : In F x s) (h : S.child x s t) (l : t < u) :
    index S x s t < index S x s u := by
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨a,b.trans l⟩
  intro sub
  exact (lt_irrefl t) (Finset.mem_filter.mp
    (sub (Finset.mem_filter.mpr ⟨(mem_pieces S e).mpr h,l⟩))).2

theorem index_le (e : In F x s) (h : S.child x s t) :
    2 * index S x s t ≤ growth S x s := by
  rcases (S.bounds h).2.lt_or_eq with l|rfl
  · exact Nat.mul_le_mul_left _ (index_strict S e h l).le
  exact le_rfl

theorem index_lt (e : In F x s) (h : S.child x s t) (ne : t ≠ S.last x s) :
    2 * index S x s t + 1 < growth S x s := by
  have := index_strict S e h (lt_of_le_of_ne (S.bounds h).2 ne)
  unfold growth
  omega

theorem positive (w : x < F.width) (e : In F x s) (h : S.child x s t) : 0 < t :=
  Row.zero_lt_one.trans_le ((S.orig.positive w e).trans (S.later h))

theorem disjoint (h : S.child x s t) (k : S.child x r t) : s = r := by
  rcases lt_trichotomy s r with q|q|q
  · exact (lt_irrefl _ (S.strict h k q)).elim
  · exact q
  exact (lt_irrefl _ (S.strict k h q)).elim

/-- A segment start follows the preceding end, or the head. Includes the boundary. -/
theorem prev_first (w : x < F.width) (u : Row) :
    (prev F x u = 0 ∧ prev H x (S.first x u) = 0) ∨
    (In F x (prev F x u) ∧ prev H x (S.first x u) = S.last x (prev F x u)) := by
  have upper {t} (a : In H x t) (b : t < S.first x u) :
      ∃ s, In F x s ∧ S.child x s t ∧ s < u := by
    obtain ⟨s,e,h⟩ := S.cover a
    refine ⟨s,e,h,?_⟩
    rcases lt_trichotomy s u with l|rfl|l
    · exact l
    · exact (b.not_ge (S.bounds h).1).elim
    exact (b.asymm (S.strict (S.start x u) h l)).elim
  rcases prev_split F x u with p|⟨a,b⟩
  · refine .inl ⟨p,?_⟩
    rcases prev_split H x (S.first x u) with q|⟨e,h⟩
    · exact q
    obtain ⟨s,f,_,l⟩ := upper e h
    exact ((Row.zero_lt_one.trans_le (S.orig.positive w f)).not_ge ((prev_ge f l).trans_eq p)).elim
  refine .inr ⟨a,le_antisymm ?_ (prev_ge (S.leaf a (S.finish _ _))
    (S.strict (S.finish _ _) (S.start _ _) b))⟩
  rcases prev_split H x (S.first x u) with q|⟨e,h⟩
  · rw [q]; exact Row.zero_le _
  obtain ⟨s,f,k,l⟩ := upper e h
  rcases (prev_ge f l).lt_or_eq with v|rfl
  · exact (S.strict k (S.finish _ _) v).le
  exact (S.bounds k).2

theorem prev_inside (w : x < F.width) (e : In F x s) (h : S.child x s t)
    (ne : t ≠ S.first x s) :
    S.child x s (prev H x t) ∧ prev H x t < t ∧
      index S x s t = index S x s (prev H x t) + 1 := by
  have lo := prev_ge (S.leaf e (S.start x s)) (lt_of_le_of_ne (S.bounds h).1 (Ne.symm ne))
  obtain ⟨m,l⟩ := (prev_split H x t).resolve_left
    (fun z => (positive S w e (S.start _ _)).not_ge (lo.trans_eq z))
  have b := (S.interval e).mpr ⟨m,lo,l.le.trans (S.bounds h).2⟩
  refine ⟨b,l,?_⟩
  have eq : (pieces S x s).filter (· < t) =
      insert (prev H x t) ((pieces S x s).filter (· < prev H x t)) := by
    ext v
    rw [Finset.mem_insert,Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨a,d⟩
      rcases (prev_ge (F:=H) (y:=x) (Finset.mem_filter.mp a).1 d).lt_or_eq with j|j
      · exact .inr ⟨a,j⟩
      exact .inl j
    rintro (rfl|⟨a,d⟩)
    · exact ⟨(mem_pieces S e).mpr b,l⟩
    exact ⟨a,d.trans l⟩
  have hnot : prev H x t ∉ (pieces S x s).filter (· < prev H x t) :=
    fun p => (lt_irrefl _) (Finset.mem_filter.mp p).2
  rw [index,eq,Finset.card_insert_of_notMem hnot]
  rfl

end
end R5TriMarks
