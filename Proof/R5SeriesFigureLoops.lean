import R5SeriesFigureFive

/-! 两种单出口可任意混合。内层可用局部幂式，外层保整秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Series.Figure.Nest
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
variable {K j i m n : ℕ} {p q : Data} {δ : Bool}

inductive Block (K : ℕ) : Bool → Data → Prop
  | figure {δ : Bool} {p : Data} (w : Reach K p) : Block K δ p
  | row {δ : Bool} (m : ℕ) : Block K δ (Power.row K m)
  | cap {δ : Bool} : Block K δ (Power.cap K)
  | ground : Block K true (Power.root K)
  | raise {m : ℕ} {q : Data} (w : Block K true q) (h : q.2 < (Power.row K m).2) :
      Block K true (Power.join (2+m) (Power.row K m) q)
  | attach {δ : Bool} {j : ℕ} {p q : Data} (b : Last j p) (r : tierY p.1 = K) (w : Block K true q) (h : q.2 < p.2) :
      Block K δ (plug j p q)

namespace Block

theorem inner (a : Block K δ p) : Local K p := by
  induction a with
  | figure w => exact (of_reach w).localRank
  | row m => exact (Power.row_matched _ _).localRank
  | cap => exact (Power.cap_matched _).localRank
  | ground => exact Power.local_root _
  | raise _ h ih => exact (Power.grow ih h).1
  | attach b r _ h ih => exact (inner_insert b r ih h).1.localRank

theorem matched (a : Block K false p) : Matched K p := by
  cases a with
  | figure w => exact of_reach w
  | row m => exact Power.row_matched _ _
  | cap => exact Power.cap_matched _
  | attach b r t h => exact (inner_insert b r t.inner h).1

theorem rank (a : Block K false p) : R5Translator.EqualRank p.1 p.2 := a.matched.rank

theorem weaken (a : Block K δ p) : Block K true p := by
  cases a with
  | figure w => exact .figure w
  | row m => exact .row m
  | cap => exact .cap
  | ground => exact .ground
  | raise w h => exact .raise w h
  | attach b r t h => exact .attach b r t h

theorem of_inside (a : Inside K p) : Block K δ p := by
  induction a with
  | start w => exact .figure w
  | attach b r _ h ih => exact .attach b r ih.weaken h

theorem power_children (K m n : ℕ) : Block K true (next (Power.row K m) n) := by
  induction n with
  | zero =>
    cases m with
    | zero => rw [Power.origin];exact .ground
    | succ m => rw [Power.lower];exact .row _
  | succ n ih => rw [Power.successor];exact .raise ih ((Power.active K m).less n)

theorem endpoint (a : Reach K p) (w : width p = 3) : p = Power.row K 0 := by
  rw [← Power.zero_row]
  apply a.good.of_cols (good_seed K 0)
  have u : ∀ {p}, Good K p → width p = 3 → cols p = (code (Ord.Jk (K+1))).columns := by
    rintro _ ⟨y,x,rfl,s⟩ t
    have h := s.beginB
    change (code x).columns.length = 3 at t
    rw [← t,List.take_length] at h;exact h
  exact (u a.good w).trans (u (good_seed K 0) (width_seed K 0)).symm

theorem reach_sub (a : Reach K p) (w : 3 < width p) (n : ℕ) : Block K δ (next p n) := by
  let j := width p - 1
  have t : width p = j+1 := by unfold j;omega
  have l : 3 ≤ j := by omega
  rcases (Nat.zero_le (top p j)).eq_or_lt with z|z
  · have h : Last j p := ⟨l,t,by rw [a.adjacent l (by omega),← z],_,a⟩
    exact of_inside (boundary h a _)
  exact .figure (.copy a t l z n)

theorem reach_local (a : Reach K p) (n : ℕ) : Block K true (next p n) := by
  rcases a.good.wide.eq_or_lt with w|w
  · rw [endpoint a w.symm];exact power_children K 0 n
  exact reach_sub a w n

end Block

/-- 尚未降到最内层四位弱词的局部段。 -/
inductive Moving (K : ℕ) : Data → Prop
  | figure {p : Data} (w : Reach K p) : Moving K p
  | cap : Moving K (Power.cap K)
  | row (m : ℕ) : Moving K (Power.row K m)
  | raise {m : ℕ} {q : Data} (w : Moving K q) (h : q.2 < (Power.row K m).2) :
      Moving K (Power.join (2+m) (Power.row K m) q)
  | attach {j : ℕ} {p q : Data} (b : Last j p) (r : tierY p.1 = K) (w : Moving K q) (h : q.2 < p.2) :
      Moving K (plug j p q)

namespace Moving

theorem block (a : Moving K p) : Block K true p := by
  induction a with
  | figure w => exact .figure w
  | row m => exact .row m
  | cap => exact .cap
  | raise _ h ih => exact .raise ih h
  | attach b r _ h ih => exact .attach b r ih h

theorem active (a : Moving K p) : Active p := by
  induction a with
  | figure w => exact public_active w
  | row m => exact Power.active _ _
  | cap => exact Power.cap_active _
  | raise w h ih => exact Power.next_active w.block.inner h ih
  | attach b r w h ih => exact plug_active b r w.block.inner h ih

theorem descend (a : Moving K p) (n : ℕ) : Block K true (next p n) := by
  induction a with
  | figure w => exact Block.reach_local w n
  | row m => exact Block.power_children _ _ _
  | cap => rw [Power.cap_child];exact .row _
  | raise w h ih =>
    rw [Power.join_next w.block.inner h w.active n ih.inner]
    exact .raise ih ((w.active.less n).trans h)
  | attach b r w h ih =>
    rw [plug_next b r w.block.inner h w.active n ih.inner]
    exact .attach b r ih ((w.active.less n).trans h)

theorem all (b : Last j p) (r : tierY p.1 = K) (w : Moving K q) (h : q.2 < p.2) (n : ℕ) :
    Block K false (next (plug j p q) n) := by
  have t := w.descend n
  rw [plug_next b r w.block.inner h w.active n t.inner]
  exact .attach b r t ((w.active.less n).trans h)

end Moving

theorem Inside.moving (h : Inside K p) : Moving K p := by
  induction h with
  | start a => exact .figure a
  | attach b r _ l ih => exact .attach b r ih l

theorem Inside.children (h : Inside K p) (w : 3 < width p) (n : ℕ) : Block K false (next p n) := by
  cases h with
  | start a => exact Block.reach_sub a w n
  | attach b r t l => exact Moving.all b r t.moving l n

end R5Series.Figure.Nest
