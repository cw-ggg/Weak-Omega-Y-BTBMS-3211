import YNext.WarpFace
import YNext.Quiet
import YNext.Fibre
import YNext.Seek

/-! The column at a vertical cut. The middle may have nonconsecutive row numbers. -/
namespace R5TriGeom
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.Tower
open YNext.Band (Face Vertical)
variable {X : Diagram} {s : Line} {f g : Sizes} {τ : Warp} {b n i j : ℕ}

/-- `b` is the last slot strictly below the cut, including slot zero. -/
def flatAfter (τ : Warp) (b : ℕ) : Warp where
  atSlot i := τ (min i b) + (i-b)
  zero := by simp [τ.zero]
  strict := by
    apply strictMono_nat_of_lt_succ
    intro i
    rcases lt_or_ge i b with l|l
    · simp only [min_eq_left l.le, min_eq_left (show i+1≤b from l), Nat.sub_eq_zero_of_le l.le,
        Nat.sub_eq_zero_of_le l, Nat.add_zero]
      exact τ.lt (Nat.lt_succ_self _)
    rw [min_eq_right l,min_eq_right (by omega : b≤ i+1)]
    omega

theorem flat_early (h : i≤b) : flatAfter τ b i = τ i := by
  change τ (min i b)+(i-b)=_
  rw [min_eq_left h,Nat.sub_eq_zero_of_le h,Nat.add_zero]

theorem flat_late (h : b≤ i) : flatAfter τ b i = τ b+(i-b) := by
  change τ (min i b)+(i-b)=_
  rw [min_eq_right h]

theorem flat_width (τ : Warp) (b i : ℕ) :
    (flatAfter τ b).inc i = if i<b then τ.inc i else 0 := by
  unfold Warp.inc
  split
  · rename_i h
    rw [flat_early h, flat_early h.le]
  rename_i h
  rw [flat_late (by omega : b≤ i+1),flat_late (by omega : b≤ i)]
  omega

abbrev firstBlock (X : Diagram) (s : Line) := Block.mk (X++[s]) 0

/-- All geometric input is on the retained old diagram or the active control.
The old root above the cut has thin rows or pivots in strictly earlier columns. -/
structure Cut (X : Diagram) (s : Line) (f g : Sizes) (τ : Warp) (b n : ℕ) : Prop where
  valid : OK X s
  control : Face s f (g ∘ τ) (b+1)
  root : Track X f n
  before : b+1≤n
  target : Track X g (τ b)
  quiet : ∀ i, b+1< i → i≤n → (line X (f i)).count≤2 ∨ (line X (f i)).pivot<f 0

def joint (X : Diagram) (s : Line) (f g : Sizes) (τ : Warp) (b i : ℕ) : ℕ :=
  if i≤τ b then g i else (firstBlock X s).φ (f (b + (i-τ b)))

namespace Cut
variable (c : Cut X s f g τ b n)
local notation "K" => firstBlock X s
local notation "J" => joint X s f g τ b
local notation "W" => flatAfter τ b
include c

theorem pivot : (K).P=f (b+1) := by
  change (active (X++[s])).pivot=_
  rw [lastLine,c.control.pivot]

theorem start : (K).A=f 0 := by
  change (active (X++[s])).minPt=_
  rw [lastLine,c.control.left]

theorem stage : AtBlock K :=
  AtBlock.first c.valid (by change 0<(K).P;rw [c.pivot];exact c.root.pos (Nat.succ_pos _) c.before)

theorem retained : X <+: out K := by
  have h := c.stage.retained
  change (X++[s]).dropLast <+: out K at h
  rwa [List.dropLast_concat] at h

theorem source_bound (h : 0< i) (u : i≤n) : f i≤X.length := by
  have q := (c.root.edge (i-1) (by omega)).bound
  rwa [Nat.sub_add_cancel h] at q

theorem middle (h : i≤b) : (K).φ (f i)=g (τ i) := by
  have w := c.control.cell i (Nat.lt_succ_of_le h)
  have a : (K).A≤f i := by rw [c.start];exact c.root.le (Nat.zero_le _) (h.trans (by have:=c.before;omega))
  have d : f i<(K).P := by rw [c.pivot];exact c.root.strict (Nat.lt_succ_of_le h) c.before
  have u : Cell (K).C (f i) (f (i+1)) (g (τ i)) := by
    change Cell (active (X++[s])) _ _ _
    rw [lastLine];exact w
  have r : shiftPt (K).X (f i)=g (τ i) := u.mate c.stage.ctrl
  change site (K).X (0+1) (f i)=_
  rw [c.stage.siteMid a d (List.mem_of_mem_take (u.left c.stage.ctrl)),r]
  rfl

theorem mark (i : ℕ) : J (W i)=(K).φ (f i) := by
  rcases le_or_gt i b with h|h
  · rw [flat_early h,joint,if_pos (τ.mon h),c.middle h]
  rw [flat_late h.le,joint,if_neg (by omega : ¬τ b+(i-b)≤τ b),
    Nat.add_sub_cancel_left,Nat.add_sub_of_le h.le]

theorem high (l : b< i) (u : i≤n) : (K).P≤f i ∧ f i<(K).X.length := by
  refine ⟨by rw [c.pivot];exact c.root.le l u,?_⟩
  change f i<(X++[s]).length
  rw [List.length_append,List.length_singleton]
  exact Nat.lt_succ_of_le (c.source_bound (by omega) u)

theorem no_growth (l : b< i) (u : i≤n) : width K (f i)=0 := by
  obtain ⟨lo,hi⟩ := c.high l u
  rcases Nat.eq_or_lt_of_le (show b+1≤ i from l) with rfl|q
  · apply Exact.old_width c.stage lo hi
    have e := (c.root.edge b c.before).lift (List.prefix_append X [s])
    rw [Block.row,e.father,c.pivot]
    exact e.lt
  apply Exact.rate c.stage lo hi
  have eq : (K).row (f i)=line X (f i) := lineInitial (List.prefix_append _ _) (c.source_bound (by omega) u)
    (c.root.pos (by omega) u)
  rw [eq,c.start]
  exact (c.quiet i q u).imp_right Or.inl

theorem join_edge (l : b≤ i) (u : i<n) :
    Qedge (out K) ((K).φ (f i)) ((K).φ (f (i+1))) := by
  obtain ⟨lo,hi⟩ := c.high (i:=i+1) (by omega) u
  have e := Exact.inserted_edge c.stage lo hi ((c.root.edge i u).lift (List.prefix_append X [s]))
  rw [c.no_growth (by omega) u] at e
  exact e.last

theorem splice : Qedge (out K) (g (τ b)) ((K).φ (K).P) := by
  rw [c.pivot,←c.middle le_rfl]
  exact c.join_edge le_rfl c.before

theorem stretch : Stretch K W f J n := by
  refine ⟨⟨?_⟩,fun i _ => c.mark i⟩
  intro i l
  rcases lt_or_ge i (τ b) with e|e
  · rw [joint,if_pos e.le,joint,if_pos (show i+1≤τ b from e)]
    exact (c.target.edge _ e).lift c.retained
  have t := c.before
  rw [flat_late (by omega : b≤n)] at l
  let a := b+(i-τ b)
  have q : b≤a := by unfold a;omega
  have h : W a=i := by rw [flat_late q];unfold a;omega
  have h' : W (a+1)=i+1 := by rw [flat_late (by omega : b≤a+1)];unfold a;omega
  rw [←h',←h,c.mark,c.mark]
  exact c.join_edge q (by unfold a;omega)

theorem width_formula (u : i<n) : width K (f (i+1))=if i<b then τ.inc i else 0 := by
  rw [Exact.width_eq ((c.root.edge i u).lift (List.prefix_append X [s])),
    c.stretch.inner_len u,flat_width]

theorem middle_point (l : i<b) (u : j≤τ.inc i+1) :
    pathAt ((K).φ (f i)) (inner (out K) ((K).φ (f i)) ((K).φ (f (i+1))))
      ((K).φ (f (i+1))) j = g (τ i+j) := by
  have q : i<n := by have:=c.before;omega
  have t : τ i+j≤τ b := by
    have h := τ.mon (show i+1≤b from l)
    rw [τ.step] at h;omega
  rw [c.stretch.inner_val q (by rw [flat_width,if_pos l];exact u),flat_early l.le,
    joint,if_pos t]

end Cut
end R5TriGeom
