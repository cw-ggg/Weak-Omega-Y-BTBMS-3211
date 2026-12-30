import R5SeriesFigureBlockProof

/-! 两类出口混合代换的双向保秩程序，接收任何旧嵌套点和它的所有同下标子项，宽度三的例外见 children。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5Series.Figure.Nest.Block
open BTBMS (Forest)
variable {K : ℕ} {p : Data}

def toOrdinary (s : List ℕ) := (boardY.run s).map Prod.snd

def toWeak (x : Forest) := (boardB.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) :
    toOrdinary s = some x ↔ ∃ K, Block K false (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,Board.run_graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,Board.run_graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

theorem pair (h : Block K false p) : toOrdinary p.1 = some p.2 ∧ toWeak p.2 = some p.1 ∧
    R5Translator.EqualRank p.1 p.2 := by
  have f := (graph p.1 p.2).mpr ⟨_,h⟩
  exact ⟨f,(inverse _ _).mp f,h.rank⟩

theorem extend (s : List ℕ) (x : Forest) (e : R5Translator.nested.toOrdinary s = some x) :
    toOrdinary s = some x := (graph s x).mpr (by
    obtain ⟨K,a⟩ := (Nest.graph _ _).mp e;exact ⟨K,.of_inside a⟩)

theorem extend_back (s : List ℕ) (x : Forest) (e : R5Translator.nested.toWeak x = some s) :
    toWeak x = some s := (inverse s x).mp (extend _ _ ((Nest.inverse s x).mpr e))

theorem children (h : Inside K p) (w : 3 < width p) (n : ℕ) :
    toOrdinary (next p n).1 = some (next p n).2 ∧ toWeak (next p n).2 = some (next p n).1 ∧
    R5Translator.EqualRank (next p n).1 (next p n).2 := pair (h.children w n)

end R5Series.Figure.Nest.Block

def R5Translator.blocks : R5Translator.Translation where
  toOrdinary := R5Series.Figure.Nest.Block.toOrdinary
  toWeak := R5Series.Figure.Nest.Block.toWeak
  inverse := R5Series.Figure.Nest.Block.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (R5Series.Figure.Nest.Block.graph _ _).mp h
    exact a.rank
