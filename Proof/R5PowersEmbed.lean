import R5PowersTotal
/-! 旧域嵌入与两层递归的兼容。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers.Global
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit)
variable (g : Translation)

theorem inherit_range (a : Beyond.Range g p) : Range g p := by
  induction a with
  | start h => exact .start h
  | cap _ h i => exact .cap i h
  | put _ _ h i j => exact .put i j h
  | move _ h i => exact .move i h
  | jump _ h i => exact .jump i h
  | form h => exact .form h
  | plus a b c _ _ i j => exact .plus a b c i j
  | plug a b c _ i => exact .plug a b c i
  | sum a b c _ _ i j => exact .sum a b c i j
  | mul a b _ i => exact .mul a b i
theorem include_power (h : Closure.Power (Beyond.powers g) p) : Closure.Power (powers g) p := by
  induction h with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact Closure.base _ ((power_graph g (p:=a)).mpr (inherit_range g ((Beyond.power_graph g).mp z))) u
    exact .start ((Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem extend (h : Beyond.Domain g p) : Domain g p := by
  induction h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (inherit_range g ((Beyond.power_graph g).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (include_power g ((Closure.power_graph _).mp e)) ih l


def sums := run Beyond.source

theorem local_range (a : Powers.Range Powers.source p) (h : Atom p.1) : Range Beyond.source p := by
  induction a with
  | base a => exact inherit_range _ ((Beyond.power_graph _).mp a)
  | power i b l _ ih => exact .project i b l (ih (Beyond.lift_up b).2.1.1.1)
  | sum a b c _ _ i j => exact .sum a b c (i (Beyond.lift_up a).2.1.1.1) (j (Beyond.lift_up b).2.1.1.1)

theorem includes (a : Hit Powers.sums p) : Higher.Success sums p := by
  have b := (Powers.graph _).mp a
  cases b with
  | base e => exact pair _ (power _ (inherit_range _ ((Beyond.power_graph _).mp e)))
  | power i d l h => exact pair _ (power _ (.project i d l (local_range h (Beyond.lift_up d).2.1.1.1)))
  | sum d e c h t => exact pair _ (power _ (.sum d e c (local_range h (Beyond.lift_up d).2.1.1.1)
      (local_range t (Beyond.lift_up e).2.1.1.1)))

theorem old (a : Hit Beyond.sums p) : Higher.Success sums p :=
  pair _ (extend _ ((Beyond.graph _ _ _).mp a))

theorem result (w : Window K s.val.val) (e : rho s = R x) (h : Covered K (index s)) :
    Higher.Success sums (raw s x) := includes (Powers.result w e h).1

end R5Global.Layers.Powers.Global
