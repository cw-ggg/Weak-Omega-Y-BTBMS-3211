import R5ZCheckCross

/-! 从独立指定的两端原文构造统一入口的成功证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5ZCheckCross.Cases
open R5Global R5Series.Figure R5Translator
open R5Global.Layers.Beyond (extract up strip up_times)
open R5Global.Layers.Eps (up_four)
open R5Global.Layers.ELimit.Global
open Integration (source)
variable {p q : Data} {K : ℕ}

abbrev InRange := Range source
abbrev Good := Domain source

theorem blank : Good ([],.empty) := .final ((Translation.merge_iff _ _ _ _).mpr (.inl rfl))

theorem digit : InRange ([1],.node [[]]) :=
  .start ((Translation.merge_iff _ _ _ _).mpr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inr rfl))))

theorem capOne : InRange ([1,2],.node [[],[(0,.empty)]]) := .cap digit ⟨by simp,by simp⟩

theorem seedAt (K : ℕ) : InRange (stamp K) := seed _ K

theorem step (a : InRange p) (h : Atom p.1) : InRange (cap p) := .cap a h

theorem ok (a : InRange p) : Good p := power _ a

theorem next (a : Good p) : Good (succ p) := .up a

theorem add (a : InRange p) (b : Good q) (h : Atom p.1) (l : q.1 < p.1 ++ [2]) : Good (join p q) :=
  Closure.add _ (Closure.base _ ((power_graph _).mpr a) h) b l

theorem retain {p : Data} (h : peaks.toOrdinary p.1 = some p.2) : source.toOrdinary p.1 = some p.2 := by
  apply (Translation.merge_iff _ _ _ _).mpr
  left;apply (Translation.merge_iff _ _ _ _).mpr
  right;exact (Translation.merge_iff _ _ _ _).mpr (.inl h)

theorem program {p : Data} (h : R5Series.Program.toOrdinary p.1 = some p.2) :
    source.toOrdinary p.1 = some p.2 := by
  apply retain
  rw [peaks_iff,rows_iff,combined_iff,R5Translator.graph]
  exact .inl (.inl (.inl (.inl ((R5Series.Program.graph _ _).mp h))))

theorem expandSeed (K : ℕ) : InRange (Power.lift (stamp K)) := by
  apply Integration.to_range
  exact .lift (.start ((Translation.merge_iff _ _ _ _).mpr
    (.inl (program (p:=stamp K) (R5Series.Program.yb (.seed K)))))) (Power.seed_window _)

theorem move (a : InRange p) (h : Power.Can p.1) : InRange (Exponents.Tier.move p) := .move a h

theorem three (a : InRange p) (h : Layers.Beyond.Check K p.1) (c : Gate.Zero.Clean p.1) :
    InRange (endAt 3 [(2,.empty)] p) := by
  obtain ⟨i,e⟩ := extract (rank _ a) h
  have z : InRange (up K (strip p)) := e ▸ a
  have t := Range.mul i c z
  rw [up_times,← e] at t
  exact t

theorem four (a : InRange p) (h : Layers.Beyond.Check K p.1) (c : Layers.Eps.Deep p.1)
    (l : (Gate.Fall.four (strip p)).2 < Layers.Jump.front K) :
    InRange (endAt 4 [(2,.empty),(2,.empty)] p) := by
  obtain ⟨i,e⟩ := extract (rank _ a) h
  have z : InRange (up K (strip p)) := e ▸ a
  have t := Range.rise i c l z
  rw [up_four,← e] at t
  exact t

theorem proved (h : Good p) : Succeeds unified p := pair _ h
end R5ZCheckCross.Cases
