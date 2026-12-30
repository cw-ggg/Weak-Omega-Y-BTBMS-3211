import R5SeriesFigureAnyWords

/-! 第一父号及其全部祖先由原始数的严格后缀最小值给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Affine (num)
open Digit (jump parent)
open Grid (Stamp)
variable {s : List ℕ} {p : Data} {y : GeneratedExpr} {x : Cut} {K j i k m r : ℕ}

def value (s : List ℕ) (i : ℕ) := num s (i+2)

def father (s : List ℕ) (i : ℕ) := Nat.findGreatest (fun k => value s k < value s i) (i-1)

def delta (s : List ℕ) (i : ℕ) := value s i - value s (father s i)

def Trail (s : List ℕ) (k i : ℕ) := ∀ j < i+1, k < j → value s k < value s j

instance (s : List ℕ) (k i : ℕ) : Decidable (Trail s k i) := by unfold Trail;infer_instance

def Scene (K : ℕ) (y : GeneratedExpr) (x : Cut) :=
  Shape K (board y) (R5PointAnchor.code x).columns

namespace Scene

theorem good (a : Scene K y x) : Good K (raw y x) := ⟨_,_,rfl,a⟩

theorem stamp (a : Scene K y x) (l : 2 ≤ i) (w : i < width (raw y x)) :
    Stamp (board y) (i+2) (first x.val.val i+2) (parent x.val.val i+2) := by
  obtain ⟨r,m,b,_,_,e⟩ := Shape.atCol a l w
  have f : first x.val.val i = r := left_dbl (p:=raw y x) e
  have d : parent x.val.val i = m := top_dbl (p:=raw y x) e
  rw [f,d];exact b

theorem edge (a : Scene K y x) (l : 2 ≤ i) (w : i < width (raw y x)) :
    board y G (parent x.val.val i+2) (i+2) := by
  have b := a.stamp l w
  have e := b.high
  exact Table.lower e (Loc.of_bit ((Shape.attached a le_rfl (by decide) (by omega) ((lt e).trans
    (bound e))).mpr ⟨rfl,rfl⟩)) Grid.GH.le

end Scene

theorem closest (a : Good K p) (l : 2 ≤ i) (w : i < width p) :
    let r := first p.2 i
    r < i ∧ value p.1 r < value p.1 i ∧ ∀ k, r < k → k < i → value p.1 i ≤ value p.1 k := by
  dsimp only
  refine ⟨(column a l w).1,?_,?_⟩
  · rw [value,value,formula a l w,Digit.jump];omega
  obtain ⟨y,x,rfl,t⟩ := a
  have b := Scene.stamp t l w
  intro k h v
  apply wall (s:=y.val) ((bound b.low).trans_eq (code_n _)) (by omega : 0 < k+2)
    (Nat.add_lt_add_right v _)
  intro g u e
  have z := b.order
  change first x.val.val i < k at h
  rcases b.limit e with ⟨_,c⟩|⟨_,c⟩ <;> omega

theorem father_eq (a : Good K p) (l : 2 ≤ i) (w : i < width p) : father p.1 i = first p.2 i := by
  obtain ⟨r,h,d⟩ := closest a l w
  let P := fun k => value p.1 k < value p.1 i
  have f : P (first p.2 i) := h
  have t : first p.2 i ≤ i-1 := by omega
  have e := Nat.findGreatest_le (P:=P) (i-1)
  refine le_antisymm (le_of_not_gt fun u => ?_) (Nat.le_findGreatest t f)
  exact (Nat.findGreatest_spec t f).not_ge (d _ u (e.trans_lt (by omega)))

theorem delta_eq (a : Good K p) (l : 2 ≤ i) (w : i < width p) : delta p.1 i = jump p.2 i := by
  rw [delta,father_eq a l w,value,value,formula a l w,Nat.add_sub_cancel_left]

theorem Scene.trail (a : Scene K y x) (l : 2 ≤ k) (v : k < i) (w : i < width (raw y x)) :
    Trail y.val.val k i ↔ board y G (k+2) (i+2) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have g : 2 ≤ i := by omega
    have t := a.stamp g w
    let r := first x.val.val i
    have f : r < i ∧ value y.val.val r < value y.val.val i ∧ ∀ j, r < j → j < i →
        value y.val.val i ≤ value y.val.val j := closest a.good g w
    obtain ⟨u,d,z⟩ := f
    have high (j : ℕ) (h : r < j) (s : j < i+1) : value y.val.val r < value y.val.val j := by
      rcases (Nat.le_of_lt_succ s).eq_or_lt with rfl|e
      · exact d
      exact d.trans_le (z _ h e)
    rcases lt_trichotomy k r with o|o|o
    · rw [branch t.low (Nat.add_lt_add_right o 2) le_rfl,← ih _ u o (u.trans w)]
      refine ⟨fun b j h y => b j (by omega) y,?_⟩
      intro b j h y
      rcases le_or_gt j r with c|c
      · exact b j (by omega) y
      exact (b _ (Nat.lt_succ_self _) o).trans (high j c h)
    · subst k;exact iff_of_true (fun j u v => high j v u) t.low
    refine iff_of_false (fun b => (b _ (Nat.lt_succ_self i) v).not_ge (z k o v)) ?_
    intro h
    change first x.val.val i < k at o
    have b := t.order
    rcases t.limit h with ⟨_,c⟩|⟨_,c⟩ <;> omega

end R5Series.Figure.All
