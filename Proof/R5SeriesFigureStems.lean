import R5SeriesFigureBundle

/-! 并入单头及重复双头的两向译码。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5Series.Figure.Nest.Floor
open BTBMS (Forest)
variable {K : ℕ} {p : Data}

def toOrdinary (s : List ℕ) := (viewY.run s).map Prod.snd

def toWeak (x : Forest) := (viewB.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) :
    toOrdinary s = some x ↔ Bundle (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,View.run_graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,View.run_graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

end R5Series.Figure.Nest.Floor

namespace R5Translator

def terminal : Translation where
  toOrdinary := R5Series.Figure.Nest.Floor.toOrdinary
  toWeak := R5Series.Figure.Nest.Floor.toWeak
  inverse := R5Series.Figure.Nest.Floor.inverse
  sound h := ((R5Series.Figure.Nest.Floor.graph _ _).mp h).rank

def stems : Translation := blocks.merge terminal

end R5Translator

namespace R5Series.Figure.Nest.Floor
open R5Translator (stems blocks EqualRank)
variable {K j m n : ℕ} {p : Data}

def Full (p : Data) := (∃ K, Block K false p) ∨ Bundle p

def Paired (p : Data) := stems.toOrdinary p.1 = some p.2 ∧ stems.toWeak p.2 = some p.1 ∧
  EqualRank p.1 p.2

theorem full_graph (s : List ℕ) (x : BTBMS.Forest) : stems.toOrdinary s = some x ↔ Full (s,x) := by
  rw [stems,R5Translator.Translation.merge_iff,Full,← Block.graph,← graph];rfl

theorem pair (a : Full p) : Paired p := by
  have e := (full_graph p.1 p.2).mpr a
  exact ⟨e,(stems.inverse _ _).mp e,stems.sound e⟩

theorem original (a : Block K false p) : Paired p := pair (.inl ⟨K,a⟩)

theorem families (a : Reach K p) (n : ℕ) : Paired (single p) ∧ Paired (many p n) ∧
    next (single p) n = many p n :=
  ⟨pair (.inr (.tip a)),pair (.inr (.repeatAt a n)),(repeats a n).1⟩

theorem optimal (b : Last j p) (m n : ℕ) : Covered stems (source j p) m n ↔ n ≤ m+1 := by
  refine ⟨necessary b _,fun h u v => ?_⟩
  have a := original (interval b m u (v.trans h)).2.1
  exact ⟨a.1,a.2.1⟩

theorem correction (b : Last j p) (m : ℕ) :
    let q := track (source j p) (m :: List.replicate (m+2) 0)
    let t := single (cut p j)
    q.1 = t.1 ∧ t.2 < q.2 ∧ stems.toOrdinary q.1 = some t.2 ∧ stems.toWeak t.2 = some q.1 ∧
      EqualRank q.1 t.2 ∧ ¬ EqualRank q.1 q.2 := by
  obtain ⟨_,a⟩ := b.path
  have u := (families (.pre a b.wide) 0).1
  obtain ⟨g,k⟩ := correct b
  dsimp only
  rw [beyond b]
  exact ⟨g.symm,k,g ▸ u.1,g ▸ u.2.1,g ▸ u.2.2,mismatch b⟩

end R5Series.Figure.Nest.Floor
