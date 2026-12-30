import R5SeriesFigureAnchorComplete

/-! 整秩双向入口及精确的成功域刻画。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Series.Figure.Gate.Piece
open Reader (weak ordinary)
open BTBMS (Forest)

def toOrdinary (s : List ℕ) := (weak.run s).map Prod.snd

def toWeak (x : Forest) := (ordinary.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) :
    toOrdinary s = some x ↔ ∃ K, Piece K false (s,x) := by
  simp only [toOrdinary,Option.map_eq_some_iff,Reader.graph]
  constructor
  · rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
    change t = s at e;rw [← e];exact a
  exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

theorem inverse (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  simp only [toWeak,Option.map_eq_some_iff,Reader.graph]
  refine ⟨fun h => ⟨_,⟨h,rfl⟩,rfl⟩,?_⟩
  rintro ⟨⟨t,y⟩,⟨a,e⟩,rfl⟩
  change y = x at e;rw [← e];exact a

end R5Series.Figure.Gate.Piece
namespace R5Translator
open R5Series.Figure.Gate

def ports : Translation where
  toOrdinary := Piece.toOrdinary
  toWeak := Piece.toWeak
  inverse := Piece.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (Piece.graph _ _).mp h;exact a.matched.rank

end R5Translator
namespace R5Series.Figure.Gate
open R5Translator (EqualRank ports)
open Reader (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q t : Data}

def Success (p : Data) := ports.toOrdinary p.1 = some p.2 ∧ ports.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

theorem Piece.pair (a : Piece K false p) : Success p := by
  have t := (Piece.graph p.1 p.2).mpr ⟨K,a⟩
  exact ⟨t,(Piece.inverse _ _).mp t,a.matched.rank⟩

theorem success_iff (p : Data) : Success p ↔ ∃ K, Piece K false p :=
  ⟨fun h => (Piece.graph _ _).mp h.1,fun ⟨_,t⟩ => t.pair⟩

theorem Window.exact (a : Window K j r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    Success p ↔ Occupied K j r q p ∧ Piece K true (body p) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good u =>
      have v := a.single e h
      exact (All.no_single u a.roof.wide v).elim
    | @port i m s t _ f g d l =>
      have w : Occupied k i m s (pack i m s t) := ⟨_,d.short.1,l,rfl⟩
      have y := (w.matched f g).tier
      have step : tierY (pack i m s t).1 = K := by
        have z := congrArg (List.take 5) a.front
        have m' := a.roof.wide
        rw [List.take_take,List.take_take,min_eq_left (by omega), (All.word a.roof.good).head] at z
        rw [tierY,← List.getElem?_take_of_lt (by decide : 1 < 5),z]
        change K+4-4=K;omega
      obtain rfl : k = K := y.symm.trans step
      obtain ⟨rfl,rfl,rfl⟩ := a.unique e (w.window f g)
      have eq := (unpack f g d.short.1 l).2.2.2.2.1
      rw [eq];exact ⟨w,d⟩
  rintro ⟨b,d⟩
  obtain ⟨_,l,t⟩ := a.index e h
  have g : slice p = p := by
    obtain ⟨u,w⟩ := b.whole a.roof h
    rw [slice,u,w,List.take_length];exact Prod.ext rfl (All.full p le_rfl)
  exact ⟨_,(g.symm.trans t).symm ▸ Piece.port (δ:=false) a.roof h d l⟩

theorem Window.exactY (a : Window K j r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    (∃ x, ports.toOrdinary p.1 = some x) ↔ spanY p.1 = p.1.length ∧
      (weak.parse K (bodyY p.1).length true (bodyY p.1)).isSome := by
  rw [(a.complete e h).2,Option.isSome_iff_exists]
  constructor
  · rintro ⟨x,f⟩
    obtain rfl : x = p.2 := (e.identify (ports.sound f)).mp rfl |>.symm
    obtain ⟨v,t⟩ := (a.exact e h).mp ⟨f,(ports.inverse _ _).mp f,e⟩
    exact ⟨v,_,(weak.inner_graph _ _ _).mpr ⟨t,rfl⟩⟩
  rintro ⟨v,b,y⟩
  obtain ⟨c,z⟩ := (weak.inner_graph _ _ _).mp y
  have u : b = body p := Prod.ext z ((c.short.1.equal (a.index e h).1).mp z)
  exact ⟨_,((a.exact e h).mpr ⟨v,u ▸ c⟩).1⟩

theorem Window.exactB (a : Window K j r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    (∃ s, ports.toWeak p.2 = some s) ↔ spanB p.2 = width p ∧
      (ordinary.parse K (bodyB p.2).cols.length true (bodyB p.2)).isSome := by
  rw [← (a.complete e h).1,(a.complete e h).2,Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,f⟩
    have d := (ports.inverse _ _).mpr f
    obtain rfl : s = p.1 := (e.identify (ports.sound d)).mpr rfl |>.symm
    obtain ⟨v,t⟩ := (a.exact e h).mp ⟨d,f,e⟩
    exact ⟨v,_,(ordinary.inner_graph _ _ _).mpr ⟨t,rfl⟩⟩
  rintro ⟨v,b,y⟩
  obtain ⟨c,z⟩ := (ordinary.inner_graph _ _ _).mp y
  have u : b = body p := Prod.ext ((c.short.1.equal (a.index e h).1).mpr z) z
  exact ⟨_,((a.exact e h).mpr ⟨v,u ▸ c⟩).2.1⟩

end R5Series.Figure.Gate
