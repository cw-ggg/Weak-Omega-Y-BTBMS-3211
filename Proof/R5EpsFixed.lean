import R5EpsGap
/-! 正局部指标的两侧固定点判据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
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

def Base (o : Ordinal.{0}) := o = 1 ∨ ω ^ o = o

theorem Base.pos (d : Base o) : 0 < o := by
  rcases d with rfl|d
  · exact zero_lt_one
  rw [← d];exact opow_pos _ omega0_pos

theorem Base.principal (d : Base o) : IsPrincipal (· + ·) o := by
  rcases d with rfl|d
  · simp
  rw [← d];exact isPrincipal_add_omega0_opow _

theorem bracket (l : 0 < o) (d : ¬ Base o) : ∃ a, Base a ∧ a < o ∧ o < epsilonAbove a := by
  have p : 1 < o := (Order.one_le_iff_ne_zero.mpr l.ne').lt_of_ne (fun h => d (.inl h.symm))
  by_cases k : o < epsilonAbove 1
  · exact ⟨1,.inl rfl,p,k⟩
  let I := {u : Set.Iio o // ω ^ (u.val : Ordinal.{0}) = u.val}
  let f : I → Ordinal.{0} := fun i => i.val.val
  let a := ⨆ i, f i
  have u := (le_of_not_gt k).lt_of_ne (fun e => d (.inr (e ▸ epsilonAbove_fixed 1)))
  haveI : Nonempty I := ⟨⟨⟨_,u⟩,epsilonAbove_fixed _⟩⟩
  have fix : ω ^ a = a := by
    unfold a
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    exact congrArg iSup (funext (fun i : I => i.property))
  have j : a < o := (show a ≤ o from Ordinal.iSup_le (fun i => i.val.property.le)).lt_of_ne
    (fun e => d (.inr (e ▸ fix)))
  refine ⟨a,.inr fix,j,?_⟩
  by_contra! b
  have r := b.lt_of_ne (fun e => d (.inr (e ▸ epsilonAbove_fixed a)))
  exact (epsilonAbove_lt a).not_ge (Ordinal.le_iSup f ⟨⟨_,r⟩,epsilonAbove_fixed _⟩)

theorem deep (m : Inner K (raw s x)) : Deep s.val.val ↔ Base (R x) := by
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing s with
  | h x ih =>
    constructor
    · intro k
      by_contra d
      obtain ⟨a,f,l,u⟩ := bracket m.1.1.info.1 d
      obtain ⟨t,y,rfl,g⟩ := Short.exists K f.pos (l.trans ((Figure.Nest.rank_lt _ _).mpr m.1.2))
      have b := (Beyond.inner g).mpr (l.trans ((Beyond.inner m.1).mp m))
      have w := (ih _ ((Figure.Nest.rank_lt _ _).mp l) b).mpr f
      have r := basis b w ((agree b).mp w)
      obtain ⟨q,h,z,e⟩ := inside m k.1 r l u
      exact (raised r h z).1 (by rw [← e];exact k)
    intro d
    by_contra h
    obtain ⟨t,y,f,b,l,u⟩ := gapY m ((Figure.Gate.Zero.principal_iff m.1).mpr d.principal) h
    have r := basis f b ((agree f).mp b)
    obtain ⟨v,z,w⟩ := door r
    have j := (m.1.1.lt r.top).mp u
    rw [w.eq] at j
    rcases d with e|d
    · exact f.1.1.info.1.ne' (Order.lt_one_iff.mp (l.trans_eq e))
    exact ((Figure.Nest.rank_lt _ _).mpr j).not_ge (w.rank.trans_le (epsilonAbove_le l d))

theorem deepB (m : Inner K (raw s x)) : DeepB x ↔ Base (R x) := (agree m).symm.trans (deep m)

theorem cert (m : Inner K p) (h : Deep p.1) : Basis K p := by
  obtain ⟨_,_,rfl,_⟩ := Figure.Gate.Zero.real m.1
  exact basis m h ((agree m).mp h)

end R5Global.Layers.Eps
