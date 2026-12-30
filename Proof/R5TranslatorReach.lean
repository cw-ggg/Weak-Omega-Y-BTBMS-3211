import R5TranslatorIncrease
import R5SeriesFigureArchDirect
import R5ELimit

/-! 更换底层译码器保留全部层间和层内构造。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Translator.Integration
open R5Series.Figure (Data)
open R5Global.Layers.ELimit.Global
variable {f g : Translation} {p : Data}

def Preserves (g f : Translation) := ∀ p : Data, f.toOrdinary p.1 = some p.2 → g.toOrdinary p.1 = some p.2

theorem ranges (h : Preserves g f) (v : Range f p) : Range g p := by
  induction v with
  | @start p d =>
    rcases (Translation.merge_iff _ _ _ _).mp d with y|y
    · rcases (Translation.merge_iff _ _ _ _).mp y with z|z
      · exact R5Global.Layers.ELimit.Global.base _ (h p z)
      exact .start ((Translation.merge_iff _ _ _ _).mpr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inr z))))
    exact .start ((Translation.merge_iff _ _ _ _).mpr (.inr y))
  | cap _ a i => exact .cap i a
  | put _ _ a i j => exact .put i j a
  | move _ a i => exact .move i a
  | jump _ a i => exact .jump i a
  | form a => exact .form a
  | plus a b c _ _ i j => exact .plus a b c i j
  | plug a b c _ i => exact .plug a b c i
  | sum a b c _ _ i j => exact .sum a b c i j
  | mul a b _ i => exact .mul a b i
  | rise a b c _ i => exact .rise a b c i
  | join a b c _ _ i j => exact .join a b c i j
  | peak a b c _ i => exact .peak a b c i

theorem terms (h : Preserves g f) (v : R5Global.Closure.Power (powers f) p) :
    R5Global.Closure.Power (powers g) p := by
  induction v with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (R5Global.Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact R5Global.Closure.base _ ((power_graph g (p:=a)).mpr (ranges h ((power_graph f).mp z))) u
    exact .start ((R5Global.Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem expand (h : Preserves g f) (v : Domain f p) : Domain g p := by
  induction v with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (ranges h ((power_graph f).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih =>
    exact R5Global.Closure.add _ (terms h ((R5Global.Closure.power_graph _).mp e)) ih l

theorem to_range (v : R5Global.Power.Range g p) : Range g p := by
  have u : R5Global.Layers.Eps.Global.Range g p := by
    apply R5Global.Layers.Eps.Global.previous
    apply R5Global.Layers.Beyond.inherit_range
    apply R5Global.Layers.Higher.inherit_range
    apply R5Global.Layers.inherit_range
    apply R5Global.Exponents.Tier.inherit_range
    exact R5Global.Exponents.inherit_range _ v
  clear v
  induction u with
  | start a => exact .start a
  | cap _ a i => exact .cap i a
  | put _ _ a i j => exact .put i j a
  | move _ a i => exact .move i a
  | jump _ a i => exact .jump i a
  | form a => exact .form a
  | plus a b c _ _ i j => exact .plus a b c i j
  | plug a b c _ i => exact .plug a b c i
  | sum a b c _ _ i j => exact .sum a b c i j
  | mul a b _ i => exact .mul a b i
  | rise a b c _ i => exact .rise a b c i
  | join a b c _ _ i j => exact .join a b c i j

theorem to_term (v : R5Global.Closure.Power (R5Global.Power.powers g) p) :
    R5Global.Closure.Power (powers g) p := by
  induction v with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (R5Global.Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact R5Global.Closure.base _ ((power_graph g (p:=a)).mpr (to_range ((R5Global.Power.power_graph g).mp z))) u
    exact .start ((R5Global.Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem algebraic (a : R5Global.Power.Domain g p) : Domain g p := by
  induction a with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (to_range ((R5Global.Power.power_graph g).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih =>
    exact R5Global.Closure.add _ (to_term ((R5Global.Closure.power_graph _).mp e)) ih l

open R5Series.Figure.Gate

theorem before (a : lanes.toOrdinary p.1 = some p.2 ∨ stems.toOrdinary p.1 = some p.2) :
    arches.toOrdinary p.1 = some p.2 := by
  have b := (inherits _ _ a).1
  have c := (Zero.extends_ports b).1
  have d := (Fall.extends_chambers c).1
  exact (Arch.extends_cycles (Cycle.extends_waves (Wave.extends_falls d).1).1).1

def source := (arches.merge (peaks.merge R5Global.nil)).merge R5Global.Layers.Beyond.source

theorem previous : Preserves source Closure.core := by
  intro p a
  rw [Closure.core,wide,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at a
  rw [source,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  left
  rcases a with (v|(v|v))|v
  · exact .inl (before (p:=p) (.inl ((Translation.merge_iff _ _ _ _).mpr (.inl v))))
  · exact .inl (before (p:=p) (.inr v))
  · exact .inr (.inl v)
  exact .inr (.inr v)

theorem local_base : Preserves source R5Global.Layers.Beyond.source :=
  fun _ e => (Translation.merge_iff _ _ _ _).mpr (.inr e)

end R5Translator.Integration
