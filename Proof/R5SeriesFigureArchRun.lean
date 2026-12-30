import R5SeriesFigureArchComplete

/-! 包含任意有限非增指标路径、下一 ζ 数与相邻段幂式的双向程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Arch
open Side (weak ordinary)
open R5Translator (EqualRank)
open BTBMS (Forest)

def toOrdinary (s : List ℕ) := (weak.run s).map Prod.snd

def toWeak (x : Forest) := (Side.ordinary.run x).map Prod.fst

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

end R5Series.Figure.Gate.Arch
namespace R5Translator
open R5Series.Figure.Gate

def arches : Translation where
  toOrdinary := Arch.toOrdinary
  toWeak := Arch.toWeak
  inverse := Arch.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (Arch.graph _ _).mp h;exact a.outer.rank

end R5Translator
namespace R5Series.Figure.Gate.Arch
open R5Translator (EqualRank cycles arches)
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

def Success (p : Data) := arches.toOrdinary p.1 = some p.2 ∧ arches.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

def Added (p : Data) := Success p ∧ Refused cycles p

theorem Shape.pair (a : Shape K false p) : Success p := by
  have t := (graph p.1 p.2).mpr ⟨K,a⟩
  exact ⟨t,(inverse _ _).mp t,a.outer.rank⟩

theorem success_iff (p : Data) : Success p ↔ ∃ K, Shape K false p :=
  ⟨fun h => (graph _ _).mp h.1,fun ⟨_,t⟩ => t.pair⟩

theorem extends_cycles {s : List ℕ} {x : Forest} (a : cycles.toOrdinary s = some x) : Success (s,x) := by
  obtain ⟨_,d⟩ := (Cycle.graph _ _).mp a;exact (Shape.old d).pair

theorem weak_success (a : Short K s) : (weak.inner K s.1).isSome ↔ Shape K true s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(weak.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (weak.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext t ((b.short.1.equal a.1).mp t)
  exact k ▸ b

theorem ordinary_success (a : Short K s) : (Side.ordinary.inner K s.2).isSome ↔ Shape K true s := by
  rw [Option.isSome_iff_exists]
  refine ⟨?_,fun b => ⟨_,(Side.ordinary.inner_iff _ _ _).mpr ⟨b,rfl⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨b,t⟩ := (Side.ordinary.inner_iff _ _ _).mp e
  have k : p = s := Prod.ext ((b.short.1.equal a.1).mpr t) t
  exact k ▸ b

end R5Series.Figure.Gate.Arch
