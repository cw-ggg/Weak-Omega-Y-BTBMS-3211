import R5ELimitCover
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

open Level (root)

def Double (a : Ordinal.{0}) := Limit a ∧ ∀ b, b < a → ceilingE b < a

theorem floor (h : 1 ≤ o) : ∃ a, Start a ∧ a ≤ o ∧ o < ceilingE a := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    by_cases d : Start o
    · exact ⟨_,d,le_rfl,gt _⟩
    have m : 1 < o := h.lt_of_ne (fun e => d (.inl e.symm))
    have k : ∃ b, Base b ∧ b < o ∧ o ≤ epsilonAbove b := by
      by_cases c : Base o
      · obtain ⟨b,u,v,e⟩ := predecessor m (c.resolve_left m.ne') (fun l => d (.inr l))
        exact ⟨b,u,v,e.ge⟩
      obtain ⟨b,u,v,e⟩ := Eps.bracket (zero_lt_one.trans m) c
      exact ⟨b,u,v,e.le⟩
    obtain ⟨b,u,v,e⟩ := k
    obtain ⟨a,z,l,t⟩ := ih b v (Order.one_le_iff_ne_zero.mpr u.pos.ne')
    exact ⟨a,z,l.trans v.le,e.trans_lt ((Eps.limit a).2.2 _ t)⟩

theorem previous (d : Limit o) (m : ¬ Double o) : ∃ a, Start a ∧ a < o ∧ ceilingE a = o := by
  obtain ⟨b,g⟩ := not_forall.mp (show ¬ ∀ b, b < o → ceilingE b < o from fun z => m ⟨d,z⟩)
  obtain ⟨l,k⟩ := Classical.not_imp.mp g
  rcases lt_or_ge b 1 with p|p
  · exact ⟨_,.inl rfl,d.1,(Eps.least d d.1).antisymm ((le_of_not_gt k).trans (Eps.least (Eps.limit _) (p.trans (gt _))))⟩
  obtain ⟨a,c,i,j⟩ := floor p
  exact ⟨a,c,i.trans_lt l,(Eps.least d (i.trans_lt l)).antisymm ((le_of_not_gt k).trans (Eps.least (Eps.limit _) j))⟩

theorem rootDouble (K : ℕ) : Double (root K) := by
  by_contra k
  obtain ⟨a,h,l,e⟩ := previous (rootLimit _) k
  obtain ⟨s,x,rfl,b⟩ := Short.exists K h.base.pos (l.trans ((ltJ _).trans (Higher.aboveJ K)))
  have d := (Beyond.inner b).mpr (l.trans (ltJ _))
  exact (reached (p:=raw s x) ⟨_,_,rfl,d,rfl,h.base⟩ h l).2.ne e

namespace Global

theorem cover (h : Start a) (c : Covered K a) (l : a < root K) : Covered K (ceilingE a) := by
  obtain ⟨s,x,rfl,b⟩ := Short.exists K h.base.pos (l.trans ((ltJ _).trans (Higher.aboveJ K)))
  have d := (Beyond.inner b).mpr c.1
  have j := (start d).mpr h
  obtain ⟨_,_,e,m,r,_⟩ := address d j (below l)
  rw [← r,match_iff m,← e]
  exact .peak d j ((Figure.Nest.rank_lt _ _).mp (l.trans_eq (base_eq K).symm)) ((match_iff d).mp c)

theorem double_iff (h : o ≤ J K) : Full K o ↔ ∀ v, v < o → Double v → Covered K v := by
  refine ⟨fun f _ l _ => f _ l,fun f => (full_iff h).mpr ?_⟩
  intro v l d
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases m : Double v
    · exact f _ l m
    obtain ⟨a,t,b,rfl⟩ := previous d m
    refine cover t ?_ (below_iff.mp (l.trans_le h))
    rcases t with rfl|t
    · exact one _
    exact ih a b (b.trans l) t

end Global
end R5Global.Layers.ELimit
