import R5SeriesFigureFallComplete

/-! 包含低尾首个 ε 点与其下幂式的双向程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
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

end R5Series.Figure.Gate.Fall
namespace R5Translator
open R5Series.Figure.Gate

def falls : Translation where
  toOrdinary := Fall.toOrdinary
  toWeak := Fall.toWeak
  inverse := Fall.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (Fall.graph _ _).mp h;exact a.outer.rank

end R5Translator
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank chambers falls)
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

def Success (p : Data) := falls.toOrdinary p.1 = some p.2 ∧ falls.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

def Added (p : Data) := Success p ∧ Refused chambers p

theorem Shape.pair (a : Shape K false p) : Success p := by
  have t := (graph p.1 p.2).mpr ⟨K,a⟩
  exact ⟨t,(inverse _ _).mp t,a.outer.rank⟩

theorem success_iff (p : Data) : Success p ↔ ∃ K, Shape K false p :=
  ⟨fun h => (graph _ _).mp h.1,fun ⟨_,t⟩ => t.pair⟩

theorem extends_chambers {s : List ℕ} {x : Forest} (a : chambers.toOrdinary s = some x) : Success (s,x) := by
  obtain ⟨_,d⟩ := (Zero.graph _ _).mp a;exact (Shape.old d).pair

theorem four_lt (b : Mark K j r p s) : s.2 < (four s).2 := by
  obtain ⟨m,n⟩ := b.limit.matched
  apply (lt m.rank n.rank).mp
  exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil,four] using
    (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4]) .nil s.1))

theorem added_four (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Added (four (pack j r p q)) := by
  have b := marked a g d.short l
  have e := (Shape.four (δ:=false) a g d l).pair
  exact ⟨e,b.not_old e.2.2 (four_lt b) le_rfl⟩

theorem added_whole (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (c : Shape K true t) (h : t.2 < (four (pack j r p q)).2) : Added (whole (pack j r p q) t) := by
  have b := marked a g d.short l
  obtain ⟨e,_,m,u⟩ := point b.limit b.short.2.2 c.short.1 h
  exact ⟨(Shape.lower (δ:=false) a g d l c h).pair,b.not_old e m u.le⟩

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

end R5Series.Figure.Gate.Fall
