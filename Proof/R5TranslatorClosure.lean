import R5TranslatorWide
import R5GlobalPowerSkip
import R5GlobalLevelTest

/-! 给定幂式生成规则上的包含关系，传到有限和与后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Translator.Closure
open R5Series.Figure (Data)
open R5Global (Atom)
open R5Global.Power (Range Domain)
variable {f g : Translation} {p : Data}

def Includes (g f : Translation) := ∀ p : Data, f.toOrdinary p.1 = some p.2 → Range g p

theorem mono_range (h : Includes g f) (w : Range f p) : Range g p := by
  induction w with
  | @start a e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with v|v
    · exact h a v
    exact .start ((Translation.merge_iff _ _ _ _).mpr (.inr v))
  | cap _ u ih => exact .cap ih u
  | lift _ u ih => exact .lift ih u

theorem mono_term (h : Includes g f) (w : R5Global.Closure.Power (R5Global.Power.powers f) p) :
    R5Global.Closure.Power (R5Global.Power.powers g) p := by
  induction w with
  | @start a e =>
    obtain ⟨v,u⟩ := (R5Global.Closure.atom_graph _).mp e
    apply R5Global.Closure.Power.start
    apply (R5Global.Closure.atom_graph _).mpr
    refine ⟨v, (Translation.merge_iff _ _ _ _).mpr ?_⟩
    rcases (Translation.merge_iff _ _ _ _).mp u with s|s
    · exact .inl ((R5Global.Power.power_graph _ (p:=a)).mpr (mono_range h ((R5Global.Power.power_graph _).mp s)))
    exact .inr s
  | up _ ih => exact .up ih

theorem mono (h : Includes g f) (w : Domain f p) : Domain g p := by
  induction w with
  | @final a e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with b|b
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl b))
    exact R5Global.Power.power _ (mono_range h ((R5Global.Power.power_graph _ (p:=a)).mp b))
  | up _ ih => exact .up ih
  | add e _ l ih =>
    exact R5Global.Closure.add _ (mono_term h ((R5Global.Closure.power_graph _).mp e)) ih l

def core := wide.merge R5Global.nil

theorem fromWide (h : wide.toOrdinary p.1 = some p.2) : Range core p :=
  R5Global.Power.base core ((Translation.merge_iff _ _ _ _).mpr (.inl h))

theorem old (h : extended.toOrdinary p.1 = some p.2) : Range core p := fromWide (keeps h)

theorem seed (k : ℕ) : extended.toOrdinary (R5Global.stamp k).1 = some (R5Global.stamp k).2 := by
  rw [extended_iff,peaks_iff,rows_iff,combined_iff,R5Translator.graph]
  exact .inr (.inl (.inl (.inl (.inl ⟨.seed k,rfl,rfl⟩))))

open R5Global (heads heads_iff Support endY_iff)

theorem head_small (u : heads.Pair p) : extended.toOrdinary p.1 = some p.2 := by
  rcases (heads_iff p).mp u with ⟨k,rfl⟩|⟨k,r⟩
  · exact seed k
  exact (extended_iff _ _).mpr (.inl ⟨k,.start r⟩)

theorem head_large (u : R5Global.Nested.heads.Pair p) : extended.toOrdinary p.1 = some p.2 := by
  rcases R5Global.Nested.heads_iff.mp u with ⟨k,rfl⟩|a
  · exact seed k
  exact (extended_iff _ _).mpr (.inl a)

theorem limit {t : Support} (h : ∀ a, t.Pair a → extended.toOrdinary a.1 = some a.2)
    (u : t.limit.toOrdinary p.1 = some p.2) : Range core p := by
  obtain ⟨a,e,v⟩ := (endY_iff _ _ _ _ _).mp u
  change p = R5Global.cap a at e
  rw [e]
  exact .cap (old (p:=a) (h a v)) (t.room v).atom

/-- 旧底层程序的每对输出可直接构造，或由一个可构造主项右乘 ω。 -/
theorem includes : Includes core R5Global.Combined.source := by
  intro p e
  rw [R5Global.Combined.source,Translation.merge_iff] at e
  rcases e with b|b
  · rw [R5Global.Nested.base,Translation.merge_iff,Translation.merge_iff] at b
    rcases b with d|d|d
    · rw [R5Global.base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at d
      rcases d with v|(v|v)|v
      · exact R5Global.Power.base _ ((Translation.merge_iff _ _ _ _).mpr (.inr v))
      · exact old ((extended_iff _ _).mpr (.inr v))
      · exact old (retains ((direct_iff _ _).mpr (.inl ((R5Series.Figure.plus_graph _ _).mp v)))).1
      exact limit (t:=heads) (fun _ => head_small) v
    · exact old ((extended_iff _ _).mpr (.inl ((R5Series.Figure.Nest.graph _ _).mp d)))
    exact limit (t:=R5Global.Nested.heads) (fun _ => head_large) d
  exact old (head_large b)

end R5Translator.Closure
