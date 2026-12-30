import R5SeriesFigureGateRead

/-! 末单头和双头程序的合并及两侧独立的成功条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 830000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank doubles)
open All (first erase Bare)
open BTBMS (Forest)
variable {p q : Data} {K i j r n : ℕ} {s : List ℕ} {x : Forest}

def toOrdinary (s : List ℕ) := (viewY.run s).map Prod.snd
def toWeak (x : Forest) := (viewB.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ Domain (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,View.graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,View.graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

theorem Domain.rank (h : Domain p) : EqualRank p.1 p.2 := by obtain ⟨_,_,b⟩ := h;exact b.rank

end R5Series.Figure.Gate
namespace R5Translator

def gates : Translation where
  toOrdinary := R5Series.Figure.Gate.toOrdinary
  toWeak := R5Series.Figure.Gate.toWeak
  inverse := R5Series.Figure.Gate.inverse
  sound h := ((R5Series.Figure.Gate.graph _ _).mp h).rank

def lanes : Translation := doubles.merge gates

end R5Translator
namespace R5Series.Figure.Gate
open R5Translator (EqualRank doubles lanes gates)
open All (first erase Bare)
open BTBMS (Forest)
variable {p q : Data} {K i j r n : ℕ} {s : List ℕ} {x : Forest}

def Full (p : Data) := (∃ K, Good K p) ∨ Domain p

theorem full_graph (s : List ℕ) (x : Forest) : lanes.toOrdinary s = some x ↔ Full (s,x) := by
  rw [R5Translator.lanes,R5Translator.Translation.merge_iff,Full,← All.graph,← graph];rfl

theorem exact_Y (s : List ℕ) : (∃ x, lanes.toOrdinary s = some x) ↔
    (∃ K, All.Word K s) ∨ ∃ K i, EndY K i s := by
  simp only [full_graph,Full,Domain,All.weak_iff,left_iff]
  constructor
  · rintro ⟨x,⟨K,h⟩|⟨K,i,h⟩⟩
    · exact .inl ⟨_,_,h⟩
    exact .inr ⟨_,_,_,h⟩
  rintro (⟨K,x,h⟩|⟨K,i,x,h⟩)
  · exact ⟨_,.inl ⟨_,h⟩⟩
  exact ⟨_,.inr ⟨_,_,h⟩⟩

theorem exact_B (x : Forest) : (∃ s, lanes.toWeak x = some s) ↔
    (∃ K, All.Double K x) ∨ ∃ K i, EndB K i x := by
  simp only [← lanes.inverse,full_graph,Full,Domain,All.ordinary_iff,right_iff]
  constructor
  · rintro ⟨s,⟨K,h⟩|⟨K,i,h⟩⟩
    · exact .inl ⟨_,_,h⟩
    exact .inr ⟨_,_,_,h⟩
  rintro (⟨K,s,h⟩|⟨K,i,s,h⟩)
  · exact ⟨_,.inl ⟨_,h⟩⟩
  exact ⟨_,.inr ⟨_,_,h⟩⟩

def Paired (p : Data) := lanes.toOrdinary p.1 = some p.2 ∧ lanes.toWeak p.2 = some p.1 ∧
  EqualRank p.1 p.2

theorem pair (g : Full p) : Paired p := by
  have h := (full_graph p.1 p.2).mpr g
  exact ⟨h,(lanes.inverse _ _).mp h,lanes.sound h⟩

theorem End.children (g : End K i p) (n : ℕ) : Paired p ∧ Paired (next p n) ∧ Good K (next p n) := by
  obtain ⟨r,w⟩ := g.bare
  have h := (w.child n).1
  exact ⟨pair (.inr ⟨_,_,g⟩),pair (.inl ⟨_,h⟩),h⟩

theorem Window.paired (a : Window K i r p q) (e : EqualRank p.1 p.2) :
    Paired (cut p i) ∧ (0 < r → Paired (cut p (i+1)) ∧ ∀ n, Paired (next (cut p (i+1)) n)) := by
  refine ⟨pair (.inl ⟨_,a.prefix_good e⟩),fun h => ?_⟩
  have d : End K i (cut p (i+1)) := ⟨_,_,a.roof,h,a.floor_eq e h⟩
  exact ⟨(d.children 0).1,fun n => (d.children n).2.1⟩

end R5Series.Figure.Gate
