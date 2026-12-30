import R5EpsTotal
/-! 旧域嵌入与两层递归的兼容。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Eps.Global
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

theorem previous (a : Beyond.Range g p) : Range g p := by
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

open Powers (Key key AtKey at_one at_eight at_nine)

theorem at_key {i : Key} (m : AtKey i K o) (z : Base o) (c : Beyond.Covered Beyond.source K o) :
    Deep (key i K).1 ∧ Range Beyond.source (Beyond.up K (key i K)) := by
  obtain ⟨t,y,u,v,h,d,_⟩ := Powers.cert i K
  obtain ⟨x,w,rfl⟩ := m
  obtain rfl : y = x := Subtype.ext (Subtype.ext ((congrArg Prod.snd h.symm).trans w))
  rw [h] at d ⊢
  exact ⟨(deep d).mpr z,previous _ ((Beyond.match_iff _ d).mp c)⟩

theorem keys (i : Key) (K : ℕ) : Deep (key i K).1 ∧ Range Beyond.source (Beyond.up K (key i K)) := by
  cases i <;> cases K
  all_goals first
    | exact at_key (at_one _) (.inl rfl) (Beyond.one _ _)
    | exact at_key (at_eight _) (.inr (Ord.Vfixed _ 1)) (Beyond.solved_eight _)
    | exact at_key (at_nine _) (.inr (Beyond.fixed_nine _)) (Beyond.solved_nine _)

theorem inherit_range (a : Powers.Global.Range Beyond.source p) : Range Beyond.source p := by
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
  | @project k i q b l _ ih =>
    obtain ⟨h,w⟩ := keys i k
    have d := (Powers.cert i k).inner
    exact .join d b ⟨h,(Eps.bound d b h).mpr l⟩ w ih

theorem include_power (h : Closure.Power (Powers.Global.powers Beyond.source) p) : Closure.Power (powers Beyond.source) p := by
  induction h with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact Closure.base _ ((power_graph Beyond.source (p:=a)).mpr (inherit_range ((Powers.Global.power_graph Beyond.source).mp z))) u
    exact .start ((Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem extend (h : Powers.Global.Domain Beyond.source p) : Domain Beyond.source p := by
  induction h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power Beyond.source (inherit_range ((Powers.Global.power_graph Beyond.source).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (include_power ((Closure.power_graph _).mp e)) ih l


theorem old (a : Hit Powers.Global.sums p) : Higher.Success sums p :=
  pair _ (extend ((Powers.Global.graph _ _ _).mp a))

end R5Global.Layers.Eps.Global
