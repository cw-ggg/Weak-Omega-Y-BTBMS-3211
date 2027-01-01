import R5ZFrontYEntriesRows
import R5ZFrontYEntriesNames

/-! Local physical data. A span reads only consecutive final strict records.
    No predicate on returns, prices of exterior heads or membership in a cut. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontYEntries
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Outer R5Z.Fee R5ZFrontYReturn R5ZZoneYRun
open R5ZTipStruct (Grade)
open R5ZHeadWF (yFace)
variable {s t : Expr} {H b f : Letter.Word} {x d k m n : ℕ} {ts : List TreeY}
  {D : R5ZTipStruct.Codec Letter.Word} {S : Letter.Word → Prop}

/-- A contiguous piece of the physical output, starting at the absolute index i. -/
def Slice (s : Expr) (i : ℕ) (r : List (List Item)) :=
  i + r.length ≤ len s ∧ ∀ j, (h : j < r.length) → records (code s) (i+j) = r[j]

theorem Slice.cut {u v : List (List Item)} (p : Slice s x (u ++ v)) :
    Slice s x u ∧ Slice s (x+u.length) v := by
  obtain ⟨l,a⟩ := p
  rw [List.length_append] at l
  refine ⟨⟨by omega,?_⟩,by omega,?_⟩
  · intro j b;rw [a j (by rw [List.length_append];omega),List.getElem_append_left b]
  intro j b
  rw [Nat.add_assoc,a _ (by rw [List.length_append];omega),List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem Slice.cons {u : List Item} {v : List (List Item)} (p : Slice s x (u :: v)) :
    records (code s) x = u ∧ Slice s (x+1) v := by
  have h := Slice.cut (u:=[u]) (v:=v) p
  exact ⟨h.1.2 0 (by simp),h.2⟩

theorem Slice.shift (p : Slice s (2+d+1) ((forecast (code t) 2 d).take k)) (l : 3+k ≤ len t) :
    Copied s t d k := by
  intro i h
  rw [p.2 i (by rw [List.length_take,forecast_len,code_n];omega),List.getElem_take,expected]

def Cap (u : List Item) := ∀ a ∈ u, (ofLex a).2 ≤ secondRow

theorem cap (p : Cap (records (code s) x)) : Ceiling (code s) x secondRow := by
  intro i g a
  obtain ⟨b,h,_,v⟩ := cell_above a
  exact v.trans (p _ h)

def Boundary (s : Expr) (z y : ℕ) := y = len s ∨ Edge z (records (code s) y)

theorem Boundary.low (a : Boundary s x n) : Written.LowEnd (code s) x n := by
  rcases a with rfl|a
  · intro j g y;exact (lt_irrefl _ ((Table.bound y).trans_eq (code_n _))).elim
  exact edge a

/-- A complete relative head followed by an exit or its first low child. -/
structure Whole (s t : Expr) (d k : ℕ) : Prop where
  size : len t = 3+k
  rows : Slice s (2+d+1) (forecast (code t) 2 d)
  next : Boundary s (2+d) (2+d+1+k)

theorem Whole.copy (p : Whole s t d k) : Copied s t d k := by
  apply Slice.shift _ p.size.ge
  rw [List.take_of_length_le (by rw [forecast_len,code_n,p.size];omega)]
  exact p.rows

theorem Whole.layout (p : Whole s t d k) : Layout s t d := by
  have l := p.rows.1
  rw [forecast_len,code_n] at l
  have y := p.size
  exact .endAt k y (by omega) p.copy.rehang (by rw [show 3+k+d = 2+d+1+k by omega];exact p.next.low)

/-- At the first changed zone the physical row contains a nonempty early part.
    Only this row and its prefix are used in the comparison. -/
structure Split (s t : Expr) (d k i : ℕ) : Prop where
  peak : (code t).Peak (3+k) ground i
  rows : Slice s (2+d+1) ((forecast (code t) 2 d).take k)
  tail : ∃ a u, records (code s) (2+d+1+k) = entry (OneY.Normalization.push 2 d i) ground :: a :: u ∧
    ∀ b ∈ a :: u, (ofLex b).1 < 2+d
  price : R5ZFrontYReturn.Packet s t (3+k)

theorem Split.copy {i : ℕ} (p : Split s t d k i) : Copied s t d k :=
  p.rows.shift (p.peak.bound.trans_eq (code_n _)).le

theorem Split.layout {i : ℕ} (p : Split s t d k i) : Layout s t d := by
  obtain ⟨a,u,e,h⟩ := p.tail
  have b := ((has a).mp (by rw [e];exact .tail _ (.head _))).bit
  have l := (Table.bound b).trans_eq (code_n _)
  refine .charged k i (p.peak.bound.trans_eq (code_n _)) (by omega) p.copy.rehang
    (lowest p.peak) ⟨a::u,?_,List.cons_ne_nil _ _,h⟩ p.price
  rw [show 3+k+d = 2+d+1+k by omega,e]

/-- The caller supplies the actual writer's ordinary rows, minimal insertions,
    and stamped blocks. In a split block the first changed row is scanned again
    as a possible entrance in its own right. -/
inductive Block (s : Expr) (ts : List TreeY) (D : R5ZTipStruct.Codec Letter.Word) (m : ℕ) :
    ℕ → ℕ → Prop where
  | other {x : ℕ} : Other (records (code s) x) → Block s ts D m x (x+1)
  | minimal {x : ℕ} : Boundary s x (x+1) → Block s ts D m x (x+1)
  | even {d k : ℕ} {g : Grade} {b : Letter.Word} {w : List Pack} : Cap (records (code s) (2+d)) → Occurs (.even g b w) ts →
      (∀ f ns, yFace.Fin f → D.expandTip m g f ns = some (b,w) →
        ∀ t : Expr, t.val = fullHead f → Whole s t d k ∨ ∃ i, Split s t d k i) →
      Block s ts D m (2+d) (2+d+1+k)

inductive Plan (s : Expr) (ts : List TreeY) (D : R5ZTipStruct.Codec Letter.Word) (m : ℕ) : ℕ → Prop where
  | done : Plan s ts D m (len s)
  | put {x y : ℕ} : Block s ts D m x y → Plan s ts D m y → Plan s ts D m x

/-- No test on any compressed word is needed for an ordinary block. -/
theorem Block.literal {K : Type} [LinearOrder K] {key : YTip → K} {g : Grade} {vs : List Letter.Word}
    (p : Cap (records (code s) (2+d))) (o : Occurs (.even g b (vs.map bare)) ts)
    (u : R5ZTipCompress.YSide.frame.install b vs = some f)
    (a : t.val = fullHead f) (r : Whole s t d k) :
    Block s ts (dst key n) m (2+d) (2+d+1+k) := by
  refine .even p o ?_
  intro y ns h e t' l
  obtain rfl := Option.some.inj (u.symm.trans (recover h e).1)
  obtain rfl := Subtype.ext (l.trans a.symm)
  exact .inl r

def Images (D : R5ZTipStruct.Codec Letter.Word) (m : ℕ) (ts : List TreeY) (S : Letter.Word → Prop) :=
  ∀ g b w, Occurs (.even g b w) ts → ∃ f ns, S f ∧ yFace.Fin f ∧ D.expandTip m g f ns = some (b,w)

theorem Plan.entries (w : Written s H) (i : Images D m ts S) (p : Plan s ts D m 3) : Entries s S := by
  intro d a r c
  have b := a.earlier
  have v : 2+d < len s := (Table.bound r.bit).trans_eq (code_n _)
  suffices ∀ x, Plan s ts D m x → 2 < x → x ≤ 2+d →
      Written.LowEnd (code s) (2+d) (3+d) ∨ ∃ f, S f ∧ ∃ t : Expr, t.val = fullHead f ∧ Layout s t d by
    exact this 3 p (by decide) (by omega)
  intro x h
  induction h with
  | done => intro _ _;omega
  | @put x y g _ ih =>
    intro l u
    by_cases e : y ≤ 2+d
    · exact ih (by cases g <;> omega) e
    cases g with
    | other q =>
      obtain rfl : x = 2+d := by omega
      exact (other q r.bit c).elim
    | minimal q =>
      rw [show x = 2+d by omega,show 2+d+1 = 3+d by omega] at q
      exact .inl q.low
    | @even d' k g b w' h o m =>
      obtain ⟨f,ns,j,y,z⟩ := i _ _ _ o
      obtain ⟨t,tv,_⟩ := y.1.1.2
      have lyt := m f ns y z t tv
      rcases u.eq_or_lt with eq|lt
      · obtain rfl := Nat.add_left_cancel eq
        exact .inr ⟨f,j,t,tv,lyt.elim Whole.layout (fun ⟨_,q⟩ => q.layout)⟩
      have q := lyt.elim Whole.copy (fun ⟨_,q⟩ => q.copy)
      exact ((q.inside w).excludes (code_order _) l lt (lt_of_not_ge e) (cap h) a r.bit).elim
end R5ZFrontYEntries
