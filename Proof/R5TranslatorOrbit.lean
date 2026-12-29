import R5TranslatorNine
import R5SeriesFigurePlus

/-! 有限路径及末项的两侧基本列。截到 J 时用种子和移位基本列。 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace R5Translator
open R5Series (wrow orow)
open R5Series.Figure (Data Domain Reach raw width seed)
open OmegaY.PTO (rho Before child)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut below)
open R5TriProbe (R)

def orbit : Translation := peaks.merge figuresPlus

theorem orbit_iff (s : List ℕ) (t : BTBMS.Forest) : orbit.toOrdinary s = some t ↔
    peaks.toOrdinary s = some t ∨ Domain (s,t) := by
  rw [orbit,Translation.merge_iff,R5Series.Figure.plus_graph]

theorem orbit_inverse (s : List ℕ) (t : BTBMS.Forest) :
    orbit.toOrdinary s = some t ↔ orbit.toWeak t = some s := orbit.inverse s t

theorem orbit_translated {s : List ℕ} {t : BTBMS.Forest} (h : orbit.toOrdinary s = some t) :
    ∃ x : GeneratedExpr, ∃ z : Cut, x.val.val = s ∧ z.val.val = t ∧ rho x = R z ∧
      ∀ i : Before ≃r below, i x = z ∧ i.symm z = x := orbit.translated s t h

namespace Orbit
open R5Series.Figure (cut cols good_seed width_seed raw_seed raw_next)
open R5Series.Ord (V Jk)
open R5PointAnchor (code)

def Exact (y : GeneratedExpr) (x : Cut) : Prop :=
  orbit.toOrdinary y.val.val = some x.val.val ∧
  orbit.toWeak x.val.val = some y.val.val ∧ rho y = R x

variable {K : ℕ} {y : GeneratedExpr} {x : Cut}

theorem exact_of (h : orbit.toOrdinary y.val.val = some x.val.val) : Exact y x := by
  obtain ⟨a,b,u,v,r⟩ := orbit.sound h
  have f : a = y := Subtype.ext (Subtype.ext u)
  have g : b = x := Subtype.ext (Subtype.ext v)
  exact ⟨h,(orbit_inverse _ _).mp h,by rw [← f,← g,r]⟩

theorem program (h : R5Series.Program.Match y x) : Exact y x := by
  apply exact_of
  rw [orbit_iff,peaks_iff,rows_iff,combined_iff,forward]
  exact .inl (.inl (.inl (.inl (.inl h.1))))

theorem native (h : Domain (raw y x)) : Exact y x :=
  exact_of ((orbit_iff _ _).mpr (.inr h))

theorem node (h : Reach K (raw y x)) : Exact y x := native (.inl ⟨_,h⟩)

theorem wide (h : Reach K (raw y x)) (w : 3 < width (raw y x)) (n : ℕ) :
    Exact (child y n) (R5PointAnchor.child x n) := by
  apply native
  rw [← raw_next]
  exact h.sub (j:=width (raw y x)-1) (by omega) (by omega) _

theorem base (h : Reach K (raw y x)) (w : ¬ 3 < width (raw y x)) :
    y = wrow (K+1) 0 ∧ x = orow (K+1) 0 := by
  have e : cols (raw y x) = cols (seed K 0) := by
    have f := h.good.full (Nat.le_of_not_gt w)
    have q : cols (cut (raw y x) 3) = (code (Jk (K+1))).columns := by
      rw [R5Series.Figure.cols_cut]
      obtain ⟨a,b,r,t⟩ := h.good
      rw [r];exact t.beginB
    rw [f] at q
    rw [q,raw_seed,R5Series.Ord.Vstart];rfl
  have a := h.good.of_cols (good_seed K 0) e
  have b : child (R5Series.eight (K+1)) 0 = wrow (K+1) 0 := by
    rw [R5Series.wrow_zero];exact R5PointWeak.Seam.ext_zero (by omega) (by omega)
  rw [raw_seed,b,R5Series.Ord.Vstart] at a
  rw [orow,R5Series.Ord.M_zero]
  exact ⟨Subtype.ext (Subtype.ext (congrArg Prod.fst a)),
    Subtype.ext (Subtype.ext (congrArg Prod.snd a))⟩

/-- 弱侧取第 n 项，只有到达 J 时普通下标才加一。 -/
theorem fromY (h : Reach K (raw y x)) (n : ℕ) :
    Exact (child y n) (R5PointAnchor.child x (if 3 < width (raw y x) then n else n+1)) := by
  split
  · next w => exact wide h w _
  next w =>
    obtain ⟨rfl,rfl⟩ := base h w
    apply program
    simpa using R5Series.Program.second_Y K 0 n

/-- 普通侧在 J 处的第 0 项对应弱种子，其余项沿用弱侧前一个下标。 -/
noncomputable def back (K : ℕ) (y : GeneratedExpr) (x : Cut) (n : ℕ) :=
  if 3 < width (raw y x) then child y n else
  if n = 0 then OmegaY.PTO.root (K+2) else child y (n-1)

theorem fromB (h : Reach K (raw y x)) (n : ℕ) :
    Exact (back K y x n) (R5PointAnchor.child x n) := by
  unfold back
  split
  · next w => exact wide h w _
  next w =>
    cases n with
    | zero =>
      obtain ⟨rfl,rfl⟩ := base h w
      rw [if_pos rfl]
      exact program (R5Series.Program.second_B K 0 0)
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      simpa only [if_neg w] using fromY h n

theorem first (K n : ℕ) : Reach K (raw (child (R5Series.eight (K+1)) n)
    (R5PointAnchor.child (V (K+1) 2) n)) := by
  rw [← raw_seed];exact .start n

theorem second (K n m : ℕ) : Reach K (raw (child (child (R5Series.eight (K+1)) (n+1)) m)
    (R5PointAnchor.child (R5PointAnchor.child (V (K+1) 2) (n+1)) m)) := by
  rw [← raw_next,← raw_seed];exact R5Series.Figure.grandchildren _ _ _

def Children (K : ℕ) (y : GeneratedExpr) (x : Cut) (wide : Prop) [Decidable wide] :=
  (∀ m, Exact (child y m) (R5PointAnchor.child x (if wide then m else m+1))) ∧
  (∀ m, Exact (if wide then child y m else
    if m = 0 then OmegaY.PTO.root (K+2) else child y (m-1)) (R5PointAnchor.child x m))

theorem children (h : Reach K (raw y x)) : Children K y x (3 < width (raw y x)) :=
  ⟨fromY h,fromB h⟩

/-- 从末添 8 出发，第一次的下标可为零。 -/
theorem all_second (K n : ℕ) : Children K (child (R5Series.eight (K+1)) n)
    (R5PointAnchor.child (V (K+1) 2) n) (0 < n) := by
  have a := children (first K n)
  simpa only [← raw_seed,width_seed,Nat.lt_add_right_iff_pos] using a

theorem second_width (K n m : ℕ) :
    width (R5Series.Figure.next (seed K (n+1)) m) = 3+(n+m) := by
  have r := (good_seed K (n+1)).release (j:=3+n) (by rw [width_seed];omega)
    (by omega) (by rw [R5Series.Figure.seed_pivot];omega) m
  rw [r.len,R5Series.Figure.seed_pivot,show 3+n-(2+n)=1 by omega,Nat.mul_one,Nat.add_assoc]

/-- 第一次取正下标 n+1 后，第二、三次在两侧都允许任意下标。 -/
theorem all_third (K n m : ℕ) : Children K (child (child (R5Series.eight (K+1)) (n+1)) m)
    (R5PointAnchor.child (R5PointAnchor.child (V (K+1) 2) (n+1)) m) (0 < n+m) := by
  have a := children (second K n m)
  rw [← raw_next,← raw_seed,second_width] at a
  simpa only [Nat.lt_add_right_iff_pos] using a

end Orbit
end R5Translator
