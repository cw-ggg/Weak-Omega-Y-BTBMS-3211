import R5Layers
import R5SeriesFigureZeroTotal

/-! 以末 8 的全部已解内部指数为输入，跨越种子搬到下一层。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}


theorem local_short (a : Short K p) : Local K p := by
  obtain ⟨⟨s,x,rfl,_,b⟩,_⟩ := a;exact ⟨s,x,rfl,b⟩

theorem graphY : (weak.inner K w).map Prod.snd = some f ↔ Form K (w,f) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (weak.inner_iff _ _ _).mp h
    change v = w at e;subst v;exact a
  exact fun h => ⟨_,(weak.inner_iff _ _ _).mpr ⟨h,rfl⟩,rfl⟩

theorem graphB : (ordinary.inner K f).map Prod.fst = some w ↔ Form K (w,f) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,y⟩,h,rfl⟩
    obtain ⟨a,e⟩ := (ordinary.inner_iff _ _ _).mp h
    change y = f at e;subst y;exact a
  exact fun h => ⟨_,(ordinary.inner_iff _ _ _).mpr ⟨h,rfl⟩,rfl⟩

def reader : Layers.Reader where
  readY K w := (weak.inner K w).map Prod.snd
  readB K f := (ordinary.inner K f).map Prod.fst
  inverse _ _ _ := graphY.trans graphB.symm
  sound := fun h => local_short (graphY.mp h).short
noncomputable abbrev M (K : ℕ) := R (Ord.V (K+1) 2)

def edge (K : ℕ) := stop K ++ [8]

theorem under (K : ℕ) : M K < Y K := by
  rw [M,← eight_eq,Y,R5Global.less,eight,high_val (by omega : 1 ≤ 8 ∧ 8 ≤ K+1+9),R5PointWeak.y_values]
  exact .cons (.cons (.rel (by decide : 2 < 3)))

theorem short_lt (a : Short K p) : p.1 < limit K := by
  obtain ⟨v,z,rfl,d⟩ := Figure.Gate.Zero.real a
  exact low_bound (Figure.Gate.Zero.slice d).1
    ((Figure.Gate.Zero.slice d).2.1.trans_lt (((Figure.Nest.rank_lt _ _).mpr d.2).trans (under _)))

theorem raised (a : Short K p) : EqualRank (send K p).1 (send K p).2 ∧
    Window (K+1) (send K p).1 ∧ changeY K (send K p).1 = p.1 ∧ tierB (send K p).2 = K+1 := by
  obtain ⟨h,b,_,e⟩ := transfer (local_short a) (short_lt a);exact ⟨h,b,e⟩

theorem successful (a : Form K p) :
    (lift reader).toOrdinary (send K p).1 = some (send K p).2 ∧
    (lift reader).toWeak (send K p).2 = some (send K p).1 ∧ EqualRank (send K p).1 (send K p).2 := by
  have h := (fwd reader (w:=(send K p).1) (f:=(send K p).2)).mpr ⟨_,p,rfl,short_lt a.short,graphY.mpr a⟩
  exact ⟨h,((lift reader).inverse _ _).mp h,(raised a.short).1⟩

def takeDown (K : ℕ) (p : Data) : Data := (changeY K p.1,unplace p.2)

theorem undo (a : Short K p) : takeDown K (send K p) = p :=
  Prod.ext (raised a).2.2.1 (Level.recover _ _)

theorem reduce (v : Window (K+1) s.val.val) (e : rho s = R x) (b : 0 < index s) (l : index s < M K) :
    Short K (takeDown K (raw s x)) ∧ raw s x = send K (takeDown K (raw s x)) := by
  obtain ⟨q,d,h,m⟩ := lower v ((below v).mpr (l.trans (under K))) e
  have t := (transfer d h).2.2.2.1
  have z : takeDown K (raw s x) = q := by rw [m];exact Prod.ext t (Level.recover _ _)
  rw [z];refine ⟨?_,m⟩
  obtain ⟨u,y,rfl,r⟩ := d
  obtain ⟨a,k,_,f⟩ := Level.paired v e
  have c : a = y := Subtype.ext (Subtype.ext (f.symm.trans (congrArg Prod.snd z)))
  subst a
  exact ⟨⟨_,_,rfl,b.trans_eq k.symm,r⟩,(Figure.Nest.rank_lt _ _).mp (k.trans_lt l)⟩

theorem index_at (v : Window (K+1) s.val.val) (e : raw s x = send K p) (a : Short K p) :
    0 < index s ∧ index s < M K := by
  obtain ⟨u,y,rfl,h⟩ := Figure.Gate.Zero.real a
  have c : unplace x.val.val = y.val.val := by
    change unplace (raw s x).2 = _;rw [e];exact Level.recover _ _
  have r := (raised h).1;rw [← e] at r
  obtain ⟨u',y',i,j,d⟩ := r
  obtain rfl : u' = s := Subtype.ext (Subtype.ext i)
  obtain rfl : y' = x := Subtype.ext (Subtype.ext j)
  obtain ⟨k,w,_,z⟩ := Level.paired v d
  obtain rfl : k = y := Subtype.ext (Subtype.ext (z.symm.trans c))
  exact ⟨h.1.info.1.trans_eq w,w.symm.trans_lt ((Figure.Nest.rank_lt _ _).mpr h.2)⟩

end R5Global.Layers.Higher
