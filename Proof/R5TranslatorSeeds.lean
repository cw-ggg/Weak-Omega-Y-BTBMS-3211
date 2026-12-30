import R5TranslatorFrontier

/-! 原始二项种子上的精确成功范围。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Translator.Integration
open R5Series R5Series.Figure R5Series.Figure.Gate
open R5Global.Layers.ELimit.Global
open R5Global.Layers (Reader lift)
open R5Global.Power (Can)
open BTBMS (Forest)
variable {x : Forest}

theorem first_low (k : ℕ) : [1,3] < R5Global.Power.low k :=
  .cons (.rel (by omega : 3 < k+4))

theorem first_small : Small [1,3] := by
  refine ⟨⟨⟨by decide,by decide⟩,by decide,?_⟩,fun k => ⟨(first_low k).ne,?_⟩⟩
  · intro t e
    have a := congrArg List.getLast? e
    simp at a
  intro h
  exact (by decide : ¬ (4:ℕ) ≤ 2) h.length_le

theorem first_left : Left [1,3] := by
  have a : ¬ Can [1,3] := fun h => (first_low _).not_ge h.2.1
  have b : R5Global.Level.Left [1,3] := ⟨first_small.1.1,first_small.1.2.1,by decide,fun u => a u.1⟩
  have c : R5Global.Exponents.Left [1,3] := ⟨b,fun u => a u.1,(first_small.2 _).1⟩
  have f : R5Global.Layers.Left [1,3] := ⟨⟨c,fun u => a u.1⟩,fun u => (first_low _).not_ge u.1.1.2.1⟩
  exact ⟨⟨⟨f,fun u => a u.1⟩,fun v => (a v).elim⟩,fun v => (a v).elim⟩

theorem no_lift (q : R5Global.Layers.Reader) : (lift q).toOrdinary [1,3] ≠ some x := by
  intro h
  obtain ⟨k,p,e,u,w⟩ := (R5Global.Layers.fwd q (w:=[1,3]) (f:=x)).mp h
  have b := (R5Global.Layers.transfer (p:=p) (q.sound w) u).2.1
  change R5Global.Power.Window (k+1) (R5Global.Layers.send k p).1 at b
  rw [← e] at b
  exact (first_low _).not_ge b.2.1

theorem first_arch : arches.toOrdinary [1,3] ≠ some x := by
  intro h
  obtain ⟨k,g⟩ := (Arch.graph [1,3] x).mp h
  have a : R5Global.Power.low k ≤ R5Global.Power.high k :=
    le_of_not_gt (List.prefix_append [1,k+4] [2,k+6,4]).le
  exact (first_low k).not_ge (a.trans (above g))

theorem first_fall : falls.toOrdinary [1,3] ≠ some x := fun e =>
  first_arch (Arch.extends_cycles (Cycle.extends_waves (Wave.extends_falls e).1).1).1

theorem no_local : R5Global.Layers.Beyond.source.toOrdinary [1,3] ≠ some x := by
  intro h
  rw [R5Global.Layers.Beyond.source,R5Global.Layers.Higher.source,
    R5Global.Layers.Beyond.extra,R5Global.Layers.Beyond.edges] at h
  simp only [Translation.merge_iff] at h
  rcases h with ((e|e)|e)|(e|e)|e|e
  · obtain ⟨k,g⟩ := (Nest.graph [1,3] x).mp e
    exact small_header first_small g.matched.header
  · exact no_lift (x:=x) _ e
  · exact first_fall (Fall.extends_chambers e).1
  · exact no_lift (x:=x) _ e
  · exact no_lift (x:=x) _ e
  · exact no_lift (x:=x) _ e
  exact first_fall e

theorem first_missing : MissingY [1,3] := by
  refine ⟨first_left,?_⟩
  by_contra n
  obtain ⟨f,h⟩ := Option.ne_none_iff_exists'.mp n
  rw [source,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at h
  rcases h with (e|e|e)|e
  · exact first_arch e
  · exact small_peaks e first_small
  · change (none : Option Forest) = some f at e;cases e
  exact no_local e

theorem first_pair : ∃ x : R5WReselectReview.Cut, OmegaY.PTO.rho (OmegaY.PTO.root 1) = R5TriProbe.R x ∧
    unified.toOrdinary [1,3] = none ∧ unified.toWeak x.val.val = none := by
  let t := OmegaY.PTO.root 1
  have e : OmegaY.PTO.rho t = R5TriProbe.R (R5WEquality.iso t) := (R5HighIntegrate.rank R5WEquality.iso t).symm
  exact ⟨R5WEquality.iso t,e,excluded (y:=t) (b:=R5WEquality.iso t) first_missing e⟩

theorem seeds (n : ℕ) : (∃ x, unified.toOrdinary [1,n+2] = some x) ↔ n ≠ 1 := by
  match n with
  | 0 =>
    let g := powers source
    have h := R5Global.Closure.term g (.up (R5Global.Closure.one g))
    exact iff_of_true ⟨_,(R5Global.Layers.ELimit.Global.pair source h).1⟩ (by decide)
  | 1 =>
    obtain ⟨_,_,f,_⟩ := first_pair
    exact iff_of_false (fun ⟨x,h⟩ => by change unified.toOrdinary [1,3] = some x at h;rw [f] at h;cases h) (by simp)
  | k+2 => exact iff_of_true ⟨_,(retains (p:=R5Global.stamp k) (Closure.seed k)).1⟩ (by omega)

end R5Translator.Integration
