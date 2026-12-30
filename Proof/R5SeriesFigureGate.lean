import R5SeriesFigureAnyNew

/-! 从 J 到末 8 的整个半开区间。若双头扫描在首个分歧处停止，记录上下界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open R5PointAnchor (code bare)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Affine (num)
open All (first erase Here State change lower cost Bare)
open Grid (dbl)
variable {p q t : Data} {s v : List ℕ} {x z : BTBMS.Forest} {K i j N r n : ℕ}

theorem lt (a : EqualRank s x) (b : EqualRank v z) : s < v ↔ x < z := by
  obtain ⟨y,t,rfl,rfl,h⟩ := a
  obtain ⟨w,u,rfl,rfl,g⟩ := b
  rw [← All.compareY,h,g,Nest.rank_lt]

theorem le (a : EqualRank s x) (b : EqualRank v z) : s ≤ v ↔ x ≤ z := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq,lt a b,a.identify b]

theorem eight (K : ℕ) : EqualRank (R5PointWeak.A (K+4) ++ [8]) (Ord.V (K+1) 2).val.val :=
  ⟨R5Series.eight (K+1),_,Ladder.y_eq Eight.ranks K none,rfl,eight_eq _⟩

structure Band (K : ℕ) (p : Data) : Prop where
  rank : EqualRank p.1 p.2
  low : R5PointWeak.A (K+4) ≤ p.1
  high : p.1 < R5PointWeak.A (K+4) ++ [8]

theorem front (K : ℕ) : (seed K 0).1 = R5PointWeak.A (K+4) := by
  have g := good_seed K 0
  have a := (All.word g).head
  rwa [List.take_of_length_le (by rw [g.len,width_seed])] at a

theorem start (K : ℕ) : (seed K 0).2 = (Ord.Jk (K+1)).val.val := by rw [raw_seed,Ord.Vstart];rfl

theorem band_iff (a : EqualRank p.1 p.2) (K : ℕ) : Band K p ↔
    (Ord.Jk (K+1)).val.val ≤ p.2 ∧ p.2 < (Ord.V (K+1) 2).val.val := by
  have b := (good_seed K 0).rank
  rw [front,start] at b
  rw [← lt a (eight K),← le b a]
  exact ⟨fun f => ⟨f.low,f.high⟩,fun ⟨l,h⟩ => ⟨a,l,h⟩⟩

theorem Band.base (a : Band K p) : p.1.take 5 = R5PointWeak.A (K+4) := by
  have f := All.take_le a.low 5
  have h := All.take_le a.high.le 5
  exact h.antisymm f

theorem Band.wide (a : Band K p) : 5 ≤ p.1.length := by
  have f := congrArg List.length a.base
  rw [List.length_take] at f
  change min 5 p.1.length = 5 at f;omega

theorem Band.real (a : Band K p) : ∃ y : GeneratedExpr, p.1 = y.val.val := by
  obtain ⟨y,_,e,_⟩ := a.rank;exact ⟨y,e.symm⟩

theorem Band.bound (a : Band K p) (w : p.1.length = N+2) : p.1 ≤ (seed K (N-3)).1 := by
  have z := a.wide
  obtain ⟨y,h⟩ := a.real
  have b := (All.mother K).coverY w (by omega) h
    (a.high.trans_eq (Ladder.y_eq Eight.ranks K none).symm)
  rw [raw_next,← raw_seed,(good_seed _ _).full (by rw [width_seed];omega)] at b;exact b

structure Roof (K i r : ℕ) (p : Data) : Prop where
  good : Good K p
  wide : 3 ≤ i
  len : width p = i+1
  mark : (cols p)[i]? = some (dbl r 0)

theorem Roof.public (a : Roof K i r p) : All.first p.2 i = r ∧ Public r ∧ r < i := by
  have b := a.wide
  have e := All.column a.good (i:=i) (by omega) (by rw [a.len];omega)
  rw [All.left_dbl a.mark] at e
  exact ⟨All.left_dbl a.mark,e.2.1,e.1⟩

theorem Roof.bare (a : Roof K i r p) (h : 0 < r) : Bare K i r (erase p i) :=
  All.strip a.good a.len a.wide (a.public.2.1.resolve_left h.ne') a.mark

def flat (i r : ℕ) (p : Data) := if 0 < r then erase p i else cut p i

theorem Roof.flat (a : Roof K i r p) : EqualRank (Gate.flat i r p).1 (Gate.flat i r p).2 := by
  rw [Gate.flat];split
  · next h => exact (a.bare h).matched.rank
  exact (a.good.pre a.wide).rank

structure Window (K i r : ℕ) (p q : Data) : Prop where
  roof : Roof K i r q
  low : (flat i r q).1 ≤ p.1
  high : p.1 < q.1
  long : i+2 < p.1.length

def Divide (K : ℕ) (p : Data) := Good K p ∨ ∃ i r q, Window K i r p q

end R5Series.Figure.Gate
