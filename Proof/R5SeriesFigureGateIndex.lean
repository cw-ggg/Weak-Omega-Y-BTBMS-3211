import R5SeriesFigureGateRun

/-! 只读本侧原始语法即可定位首个同步分歧及其正父号。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Bare Gap)
open R5PointAnchor (bare)
open Grid (dbl)
open BTBMS (Forest)
variable {p q t : Data} {K i j N r n : ℕ} {s : List ℕ} {x : Forest}

def gap (s : List ℕ) (i : ℕ) := decide (∃ j < i, num s j + 2 ≤ num s i ∧
  ∀ k < i, j < k → num s i ≤ num s k)

theorem gap_iff (s : List ℕ) (i : ℕ) : gap s i = true ↔ Gap s i := by
  rw [gap,decide_eq_true_eq,All.Gap]
  exact ⟨fun ⟨j,v,g,e⟩ => ⟨j,v,g,fun k u h => e k h u⟩,fun ⟨j,v,g,e⟩ => ⟨j,v,g,fun k u h => e k h u⟩⟩

def fullCol (x : Forest) (i : ℕ) := decide
  ((R4Validity.enc x).columns[i]? = some (TBMS.Native.Column.snoc (.snoc .nil (first x i+1) .nil) (Digit.parent x i+1) .nil))

theorem full_iff (p : Data) (i : ℕ) : fullCol p.2 i = true ↔ ∃ u m, (cols p)[i]? = some (dbl u m) := by
  rw [fullCol,decide_eq_true_eq]
  refine ⟨fun h => ⟨_,_,h⟩,?_⟩
  rintro ⟨u,m,h⟩;rw [All.left_dbl h,Digit.parent_eq,top_dbl h];exact h

def find (N : ℕ) (f : ℕ → Bool) := ((List.range N).find? fun i => 3 ≤ i && !f i).getD N

theorem at_fail (f : ℕ → Bool) (l : 3 ≤ i) (v : i < N) (h : ¬f i = true)
    (u : ∀ j, 3 ≤ j → j < i → f j = true) : find N f = i := by
  have a : ((List.range N).find? fun j => 3 ≤ j && !f j) = some i := by
    rw [List.find?_range_eq_some]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.mem_range]
    refine ⟨⟨l,by simpa using h⟩,v,?_⟩
    intro j w
    rcases lt_or_ge j 3 with t|t
    · simp [t.not_ge]
    simp [u j t w]
  rw [find,a];rfl

theorem all_pass (N : ℕ) (f : ℕ → Bool) (u : ∀ i, 3 ≤ i → i < N → f i = true) : find N f = N := by
  have a : ((List.range N).find? fun j => 3 ≤ j && !f j) = none := by
    rw [List.find?_eq_none]
    intro j h
    rcases lt_or_ge j 3 with l|l
    · simp [l.not_ge]
    simp [u j l (List.mem_range.mp h)]
  rw [find,a];rfl

def indexY (s : List ℕ) := find (s.length-2) (fun i => gap s (i+2))
def indexB (x : Forest) := find x.cols.length (fullCol x)

theorem all_indices (a : Good K p) : indexY p.1 = width p ∧ indexB p.2 = width p := by
  rw [indexY,indexB,← Nest.Floor.wide,a.len,Nat.add_sub_cancel]
  exact ⟨all_pass _ _ (fun i l v => (gap_iff _ _).mpr (All.gap a (by omega) v)),
    all_pass _ _ (fun i l v => (full_iff p _).mpr ((All.double a).shape i l v))⟩

theorem Window.indices (a : Window K i r p q) (e : EqualRank p.1 p.2) : indexY p.1 = i ∧ indexB p.2 = i := by
  have t := a.roof.wide
  have u := a.long
  rw [indexY,indexB,← Nest.Floor.wide]
  exact ⟨at_fail _ t (by omega) (mt (gap_iff _ _).mp a.not_gap)
    (fun j l v => (gap_iff _ _).mpr (a.earlier e l v).1),
    at_fail _ t (a.width_gt e) (mt (full_iff p _).mp (a.bad e))
    (fun j l v => (full_iff p _).mpr (a.earlier e l v).2)⟩

def stopY (s : List ℕ) :=
  let i := indexY s
  if 4 ≤ num s (i+2) then i+1 else i

def stopB (x : Forest) :=
  let i := indexB x
  if 0 < Digit.parent x i then i+1 else i

def offset (i r : ℕ) := if 0 < r then i+1 else i

theorem Window.stops (a : Window K i r p q) (e : EqualRank p.1 p.2) :
    stopY p.1 = offset i r ∧ stopB p.2 = offset i r := by
  obtain ⟨l,w⟩ := a.indices e
  have b : Digit.parent p.2 i = r := by
    rw [Digit.parent_eq,top]
    rcases a.column e with f|⟨rfl,f⟩ <;> rw [f]
    rfl
  simp only [stopY,stopB,l,w,b,offset]
  rcases Nat.eq_zero_or_pos r with rfl|h
  · simp [a.zero.not_ge]
  have t := (a.positive h).2.1
  simp [h,show 4 ≤ num p.1 (i+2) by omega]

theorem all_stops (a : Good K p) : stopY p.1 = width p ∧ stopB p.2 = width p := by
  obtain ⟨l,w⟩ := all_indices a
  have b : Digit.parent p.2 (width p) = 0 := by
    rw [Digit.parent_eq,top,List.getElem?_eq_none (show (cols p).length ≤ width p from le_rfl)]
  simp [stopY,stopB,l,w,b,num,← a.len]

end R5Series.Figure.Gate
