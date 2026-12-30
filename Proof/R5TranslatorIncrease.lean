import R5TranslatorAlgebra

/-! 两个方向的严格扩大。纯幂式和纯双裸头各给一族无法由另一侧的旧程序处理的输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Translator
open R5Series.Figure R5Series.Figure.Nest
variable {K : ℕ} {p : Data}

theorem double_extra (K j n : ℕ) :
    let q := All.sample (seed K (j+1)) n
    width q = 3+j+1+n+1 ∧ Succeeds algebra q ∧ extended.toOrdinary q.1 = none ∧
      extended.toWeak q.2 = none ∧ R5Global.Power.sums.toOrdinary q.1 = none ∧
      R5Global.Power.sums.toWeak q.2 = none := by
  let q := All.sample (seed K (j+1)) n
  obtain ⟨w,a⟩ := new_doubles K j n
  obtain ⟨e,u,v⟩ := (exact_new _).mp a
  have b := All.new_pairs K j n
  obtain ⟨k,t⟩ := (All.graph q.1 q.2).mp b.2.1
  refine ⟨w,wider e.1,u,v,missing _ e.2.2 ?_⟩
  exact fun h => ((new_iff _).mp a).2 ((Narrow.old_iff (Narrow.in_class t)).mp h)

theorem skip (a : R5Global.Power.Skip p.1) (h : p.1.take 5 = R5PointWeak.A (K+4)) : False := by
  have e := a.2
  rw [← List.getElem?_take_of_lt (by decide : 4 < 5),h] at e
  exact (by decide : (some 4 : Option ℕ) ≠ some 3) e

theorem other (a : R5Global.Power.Skip p.1) : wide.toOrdinary p.1 ≠ some p.2 := by
  intro e
  rcases (wide_graph p).mp e with ⟨_,h⟩|(⟨_,h⟩|h)|g
  · exact skip (p:=p) a (All.word h).head
  · exact skip (p:=p) a h.matched.header
  · cases h with
    | tip t => exact skip a (Floor.single_matched t).header
    | repeatAt t n => exact skip a (All.word (Floor.repeats t n).2).head
  exact R5Global.Power.peaks_skip g a

theorem power_extra (K n : ℕ) :
    let q := R5Global.Power.sample K (2*n+1)
    q.1 = [1,K+4,2,K+6] ++ List.replicate (2*n+1) 3 ∧ Succeeds algebra q ∧
      wide.toOrdinary q.1 = none ∧ wide.toWeak q.2 = none := by
  let q := R5Global.Power.sample K (2*n+1)
  have b := inherited (p:=q) (R5Global.Power.new_pairs K n).1
  exact ⟨R5Global.Power.form _ _,b,missing wide b.2.2 (other (R5Global.Power.skipped K n))⟩

end R5Translator
