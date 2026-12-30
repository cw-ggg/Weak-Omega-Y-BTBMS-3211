import R5SeriesFigureZeroComplete

/-! 零父号幂式和任意有限局部加法的整秩互译。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Zero
open Side (weak ordinary)
open R5Translator (EqualRank)
open BTBMS (Forest)

def toOrdinary (s : List ℕ) := (weak.run s).map Prod.snd

def toWeak (x : Forest) := (ordinary.run x).map Prod.fst

theorem graph (s : List ℕ) (x : Forest) : toOrdinary s = some x ↔ ∃ K, Top K (s,x) := by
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

end R5Series.Figure.Gate.Zero
namespace R5Translator
open R5Series.Figure.Gate

def chambers : Translation where
  toOrdinary := Zero.toOrdinary
  toWeak := Zero.toWeak
  inverse := Zero.inverse
  sound := by
    intro s x h
    obtain ⟨_,a⟩ := (Zero.graph _ _).mp h;exact a.rank

end R5Translator
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank ports chambers)
open Side (weak ordinary)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q t : Data}

def Success (p : Data) := chambers.toOrdinary p.1 = some p.2 ∧ chambers.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

theorem Top.pair (a : Top K p) : Success p := by
  have t := (graph p.1 p.2).mpr ⟨K,a⟩
  exact ⟨t,(inverse _ _).mp t,a.rank⟩

theorem success_iff (p : Data) : Success p ↔ ∃ K, Top K p :=
  ⟨fun h => (graph _ _).mp h.1,fun ⟨_,t⟩ => t.pair⟩

theorem extends_ports {s : List ℕ} {x : Forest} (a : ports.toOrdinary s = some x) : Success (s,x) := by
  obtain ⟨_,d⟩ := (Piece.graph _ _).mp a;exact (Top.old d).pair

theorem zero_exact (a : Window K j 0 p q) (e : EqualRank p.1 p.2) :
    Success p ↔ Image K j q p ∧ Form K (un j p) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @port i r s t f h d l =>
      have w := Occupied.window ⟨_,d.short.1,l,rfl⟩ f h
      have z := (a.compare e w).2.2.1;omega
    | @power i s t f d l =>
      have w : Image k i s (whole i s t) := ⟨_,d.short.1,l,rfl⟩
      obtain ⟨rfl,rfl,_,rfl⟩ := a.compare e (w.window f)
      rw [unpack f d.short.1 l];exact ⟨w,d⟩
  rintro ⟨g,d⟩
  obtain ⟨_,h,u,_⟩ := g.read a.roof
  exact ⟨K,u.symm ▸ Top.power a.roof d h⟩

theorem positive_exact (a : Window K j r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    Success p ↔ Occupied K j r q p ∧ Form K (body p) := by
  rw [success_iff]
  constructor
  · rintro ⟨k,b⟩
    cases b with
    | good g => exact (a.no_good e g).elim
    | @port i m s t f g d l =>
      have w : Occupied k i m s (pack i m s t) := ⟨_,d.short.1,l,rfl⟩
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (w.window f g)
      rw [(Gate.unpack f g d.short.1 l).2.2.2.2.1];exact ⟨w,d⟩
    | @power i s t f d l =>
      have w := Image.window f ⟨_,d.short.1,l,rfl⟩
      have z := (a.compare e w).2.2.1;omega
  rintro ⟨b,d⟩
  obtain ⟨_,l,t⟩ := a.index e h
  have g : Gate.slice p = p := by
    obtain ⟨u,w⟩ := b.whole a.roof h
    rw [Gate.slice,u,w,List.take_length];exact Prod.ext rfl (All.full p le_rfl)
  exact ⟨_,(g.symm.trans t).symm ▸ Top.port a.roof h d l⟩

theorem zero_new (a : Window K j 0 p q) (e : EqualRank p.1 p.2) : Refused ports p := by
  apply refused _ e
  intro h
  obtain ⟨k,t⟩ := (Piece.graph _ _).mp h
  change Piece k false p at t
  cases t with
  | good g => exact a.no_good e g
  | port b g d l =>
    have t := (a.compare e (Occupied.window ⟨_,d.short.1,l,rfl⟩ b g)).2.2.1;omega

end R5Series.Figure.Gate.Zero
