import R5ELimitPath
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}


theorem all (m : Inner K (raw s x)) (h : LastY s.val.val) (l : epsilonAbove (R x) < J K) :
    Cap K (raw s x) := ⟨weakAll m h l,ordAll m h l⟩

theorem address (m : Inner K (raw s x)) (h : LastY s.val.val) (l : ceilingE (R x) < J K) :
    At K (peak (raw s x)) (ceilingE (R x)) :=
  (all m h ((Eps.strict _ 1).trans l)).rank ⟨_,_,rfl,m,rfl,(deep m).mp h.1⟩ l

open Level (root)

theorem rootLimit (K : ℕ) : Limit (root K) := by
  have f : ω ^ root K = root K := fixed (by omega : 1 ≤ K+2)
  have l := (epsilonAbove_lt 1).trans_le (Powers.least _ f)
  by_contra h
  obtain ⟨a,g,m,e⟩ := predecessor l f h
  obtain ⟨s,x,rfl,b⟩ := Short.exists K g.pos (m.trans ((ltJ K).trans (Higher.aboveJ K)))
  have i := (Beyond.inner b).mpr (m.trans (ltJ _))
  obtain ⟨_,y,c⟩ := door (cert i ((deep i).mpr g))
  obtain rfl : y = R5TriProbe.node (K+1) := Figure.Gate.Anchor.eq_rank ((c.rank.trans e).trans (base_eq _).symm)
  have d := c.col;rw [Ord.node_eq] at d;exact (by cases (TBMS.Native.Expr.snoc.inj d).2 : False)

theorem below (h : a < root K) : ceilingE a < J K := (Eps.least (rootLimit K) h).trans_lt (ltJ _)

theorem below_iff : ceilingE a < J K ↔ a < root K := by
  refine ⟨fun u => ?_,below⟩
  by_contra! b
  have h := (Eps.strict a 1).trans u
  rw [J,entry_rank (by omega)] at h
  exact h.not_ge (epsilonAbove_le (b.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _))

def Start (o : Ordinal.{0}) := o = 1 ∨ Limit o

theorem Start.base (h : Start o) : Base o := h.imp_right fun d => d.2.1

theorem start (m : Inner K (raw s x)) : LastY s.val.val ↔ Start (R x) := by
  have l := Order.one_le_iff_ne_zero.mpr m.1.1.info.1.ne'
  rcases l.eq_or_lt with e|e
  · refine iff_of_true ⟨(deep m).mpr (.inl e.symm),?_⟩ (.inl e.symm)
    intro k
    obtain ⟨_,z,b,_,_,g⟩ := last_four m ((deep m).mpr (.inl e.symm)) k
    exact (epsilonAbove_lt (R z)).not_ge (g.symm.trans_le (e.ge.trans (Order.one_le_iff_ne_zero.mpr b.1.1.info.1.ne')))
  rw [limit_iff m e,Start,or_iff_right e.ne']

theorem reached (h : At K p a) (s0 : Start a) (l : a < root K) :
    At K (peak p) (ceilingE a) ∧ ceilingE a < root K := by
  obtain ⟨s,x,rfl,d,rfl,_⟩ := h
  have f := address d ((start d).mpr s0) (below l)
  refine ⟨f,(Eps.least (rootLimit K) l).lt_of_ne ?_⟩
  intro r
  obtain ⟨_,y,e,_,m,_⟩ := f
  obtain rfl : y = R5TriProbe.node (K+1) := Figure.Gate.Anchor.eq_rank ((m.trans r).trans (base_eq _).symm)
  have b := congrArg List.length ((codeB (p:=raw s x) (y:=R5TriProbe.node (K+1))).mp (congrArg Prod.snd e).symm)
  rw [Ord.node_eq,TBMS.Native.Expr.columns,List.length_append,List.length_append] at b
  have z := d.1.1.positive;change 0 < (Figure.cols (raw s x)).length at z
  change 1+1 = _ + 2 at b;omega

theorem valid (h : Inner K p) (l : LastY p.1) (v : p.2 < (stamp K).2) : Inner K (peak p) := by
  obtain ⟨s,x,rfl,_⟩ := Figure.Gate.Zero.real h.1
  have z : R x < root K := ((Figure.Nest.rank_lt _ _).mpr v).trans_eq (base_eq _)
  obtain ⟨_,_,e,b,_⟩ := address h l (below z);rw [e];exact b

end R5Global.Layers.ELimit
