import R5SeriesFigureAnyFirst

/-! 沿第一父链比较数差，首次严格下降处即为第二父号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open Digit (jump parent height)
open Grid (Stamp H)
variable {s : List ℕ} {p : Data} {y : GeneratedExpr} {x : Cut} {K j i k m r n d : ℕ}

def second (s : List ℕ) (i : ℕ) := Nat.findGreatest
  (fun k => 2 ≤ k ∧ Trail s k i ∧ delta s k < delta s i) (i-1)

theorem stable (a : Good K p) (l : Public i) (w : i < width p) (e : i ≤ n) (v : i ≤ d) :
    height p.2 n i = height p.2 d i := by
  induction i using Nat.strong_induction_on generalizing n d with
  | h i ih =>
    rcases l with rfl|l
    · rw [Digit.hzero,Digit.hzero]
    have f := column a l w
    have g := f.2.2.2.1.trans_lt f.1
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Digit.hsucc _ _ (by omega : 0 < i),Digit.hsucc _ _ (by omega : 0 < i),
      ih _ g f.2.2.1 (g.trans w) (by omega : parent p.2 i ≤ u) (by omega : parent p.2 i ≤ z)]

theorem gap_step (a : Good K p) (l : 2 ≤ i) (w : i < width p) (h : 2 ≤ parent p.2 i) :
    delta p.1 i = delta p.1 (parent p.2 i)+1 := by
  have f := column a l w
  have g := f.2.2.2.1.trans_lt f.1
  have b := column a h (g.trans w)
  have e := b.2.2.2.1.trans_lt b.1
  rw [delta_eq a l w,delta_eq a h (g.trans w),jump,jump]
  cases i with
  | zero => omega
  | succ i =>
    rw [Digit.hsucc _ _ (by omega : 0 < parent p.2 (i+1)),
      stable a b.2.2.1 (e.trans (g.trans w)) (by omega : parent p.2 (parent p.2 (i+1)) ≤ i) e.le]

theorem Scene.covers (a : Scene K y x) (l : 2 ≤ k) (v : k < i) (w : i < width (raw y x))
    (h : board y G (k+2) (i+2)) (u : parent x.val.val i < k) :
    parent x.val.val i ≤ parent x.val.val k := by
  have b := a.stamp (by omega : 2 ≤ i) w
  have t := a.stamp l (v.trans w)
  by_cases d : board y H (parent x.val.val i+2) (k+2)
  · have c := (t.peak.high d).2 rfl;omega
  obtain ⟨j,g,e,z,s,n⟩ := code_order y.val (Nat.add_lt_add_right v 2) (Nat.add_lt_add_right u 2) b.high d
  rcases t.limit s with ⟨rfl,_⟩|⟨_,o⟩
  · exact (n ((branch h z le_rfl).mpr s)).elim
  omega

theorem Scene.stairs (a : Scene K y x) (l : 2 ≤ parent x.val.val i) (w : i < width (raw y x))
    (v : k < i) (u : parent x.val.val i < k) (h : board y G (k+2) (i+2)) :
    delta y.val.val i ≤ delta y.val.val k := by
  have q : delta y.val.val i = delta y.val.val (parent x.val.val i)+1 :=
    gap_step a.good (by omega) w l
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have b := a.covers (by omega) v w h u
    have e : delta y.val.val k = delta y.val.val (parent x.val.val k)+1 :=
      gap_step a.good (by omega) (v.trans w) (l.trans b)
    rcases b.eq_or_lt with z|b
    · rw [e,← z,q]
    have t := a.edge (by omega) (v.trans w)
    have g : parent x.val.val k < k := by have := lt t;omega
    have y' := ih _ g (g.trans v) b (Table.trans t h)
    omega

theorem second_eq (a : Good K p) (l : 2 ≤ i) (w : i < width p) : second p.1 i = parent p.2 i := by
  obtain ⟨y,x,rfl,t⟩ := a
  have g : Scene K y x := t
  have b := column g.good l w
  have d : parent x.val.val i < i := b.2.2.2.1.trans_lt b.1
  have m : Public (parent x.val.val i) := b.2.2.1
  change second y.val.val i = parent x.val.val i
  rw [second,Nat.findGreatest_eq_iff]
  refine ⟨by omega,fun ne => ?_,?_⟩
  · have u := m.resolve_left ne
    have eq : delta y.val.val i = delta y.val.val (parent x.val.val i)+1 := gap_step g.good l w u
    exact ⟨u,(g.trail u d w).mpr (g.edge l w),by omega⟩
  intro k low hi f
  obtain ⟨z,b',e⟩ := f
  have v : k < i := by omega
  rcases m with u|u
  · have b0 : delta y.val.val i = jump x.val.val i := delta_eq g.good l w
    have b1 : delta y.val.val k = jump x.val.val k := delta_eq g.good z (v.trans w)
    rw [b0,b1,jump,jump,u,Digit.hzero] at e;omega
  exact e.not_ge (g.stairs u w v low ((g.trail z v w).mp b'))

end R5Series.Figure.All
