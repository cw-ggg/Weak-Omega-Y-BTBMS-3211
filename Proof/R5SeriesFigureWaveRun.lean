import R5SeriesFigureWaveComplete

/-! 包含低尾 ε 迭代上确界与相邻段幂式的双向程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Wave
open Side (weak ordinary)
open R5Translator (EqualRank)
open BTBMS (Forest)

def toOrdinary (s : List ℕ) := (weak.run s).map Prod.snd

def toWeak (x : Forest) := (ordinary.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ ∃ K, Shape K false (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,Side.graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,Side.graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

end R5Series.Figure.Gate.Wave
namespace R5Translator
open R5Series.Figure.Gate

def waves : Translation where
  toOrdinary := Wave.toOrdinary
  toWeak := Wave.toWeak
  inverse := Wave.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (Wave.graph _ _).mp h;exact a.outer.rank

end R5Translator
namespace R5Series.Figure.Gate.Wave
open R5Translator (EqualRank falls waves)
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

def Success (p : Data) := waves.toOrdinary p.1 = some p.2 ∧ waves.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

def Added (p : Data) := Success p ∧ Refused falls p

theorem Shape.pair (a : Shape K false p) : Success p := by
  have t := (graph p.1 p.2).mpr ⟨K,a⟩
  exact ⟨t,(inverse _ _).mp t,a.outer.rank⟩

theorem success_iff (p : Data) : Success p ↔ ∃ K, Shape K false p :=
  ⟨fun h => (graph _ _).mp h.1,fun ⟨_,t⟩ => t.pair⟩

theorem extends_falls {s : List ℕ} {x : Forest} (a : falls.toOrdinary s = some x) : Success (s,x) := by
  obtain ⟨_,d⟩ := (Fall.graph _ _).mp a;exact (Shape.old d).pair

open Fall (four whole marked Mark)

theorem increased (b : Mark K j r p s) (n : ℕ) : (four s).2 ≤ (row s (n+1)).2 := by
  rw [← row_one];exact (order b).monotone (by omega : 1 ≤ n+1)

theorem added_peak (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Added (peak (pack j r p q)) := by
  have b := marked a g d.short l
  have e := (Shape.peak (δ:=false) a g d l).pair
  exact ⟨e,not_old b e.2.2 (higher b) le_rfl⟩

theorem added_row (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    Added (row (pack j r p q) (n+2)) := by
  have b := marked a g d.short l
  have e := (Shape.row (δ:=false) a g d l (n+2)).pair
  exact ⟨e,not_old b e.2.2 ((increased b n).trans_lt (step b _)) (under b _).le⟩

theorem added_whole (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (c : Shape K true t) (h : t.2 < (four (row (pack j r p q) (n+1))).2) :
    Added (whole (row (pack j r p q) (n+1)) t) := by
  have b := marked a g d.short l
  obtain ⟨e,_,m,u⟩ := Fall.point (floor b _) (cap b _) c.short.1 h
  exact ⟨(Shape.lower (δ:=false) a g d l c h).pair,
    not_old b e ((increased b n).trans_lt m) (u.trans (ceiling b _)).le⟩

theorem weak_success (a : Short K s) : (weak.inner K s.1).isSome ↔ Shape K true s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(weak.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (weak.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext t ((b.short.1.equal a.1).mp t)
  exact k ▸ b

theorem ordinary_success (a : Short K s) : (ordinary.inner K s.2).isSome ↔ Shape K true s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(ordinary.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (ordinary.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext ((b.short.1.equal a.1).mpr t) t
  exact k ▸ b

end R5Series.Figure.Gate.Wave
