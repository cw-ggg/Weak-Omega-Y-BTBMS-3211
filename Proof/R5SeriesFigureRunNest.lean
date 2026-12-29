import R5SeriesFigureParse

/-! 任意有限嵌套的双向保秩程序，只接受原始输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5Series.Figure.Nest
open BTBMS (Forest)
variable {K : ℕ} {p : Data}

def toOrdinary (s : List ℕ) := (readerY.run s).map Prod.snd

def toWeak (x : Forest) := (readerB.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) :
    toOrdinary s = some x ↔ ∃ K, Inside K (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,Reader.run_graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,Reader.run_graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

theorem pair (h : Inside K p) : toOrdinary p.1 = some p.2 ∧ toWeak p.2 = some p.1 ∧
    R5Translator.EqualRank p.1 p.2 := by
  have f := (graph p.1 p.2).mpr ⟨_,h⟩
  exact ⟨f,(inverse _ _).mp f,h.rank⟩

theorem extend (s : List ℕ) (x : Forest) (e : R5Translator.figuresFast.toOrdinary s = some x) :
    toOrdinary s = some x := (graph s x).mpr (of_domain ((Fast.full_graph s x).mp e))

theorem extend_back (s : List ℕ) (x : Forest) (e : R5Translator.figuresFast.toWeak x = some s) :
    toWeak x = some s := (inverse s x).mp (extend _ _ ((Fast.full_inverse s x).mpr e))

end R5Series.Figure.Nest

def R5Translator.nested : R5Translator.Translation where
  toOrdinary := R5Series.Figure.Nest.toOrdinary
  toWeak := R5Series.Figure.Nest.toWeak
  inverse := R5Series.Figure.Nest.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (R5Series.Figure.Nest.graph _ _).mp h
    exact a.rank
