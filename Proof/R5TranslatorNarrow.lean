import R5TranslatorClosure

/-! 从两侧可判定的剩余主项中消去整个双裸头后缀类。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Translator.Narrow
open R5Series.Figure R5Series.Figure.Nest

open Affine (num)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open BTBMS (Forest)
variable {K : ℕ} {p : Data} {s : List ℕ} {x : Forest}

theorem lower (h : All.Word K s) {j : ℕ} (l : 1 ≤ j) (w : j < s.length) : 2 ≤ num s j := by
  rcases lt_or_ge j 4 with y|y
  · rw [← Affine.num_take _ (by omega : j < 5),h.head]
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
    · change 2 ≤ K+4;omega
    · rfl
    change 2 ≤ K+6;omega
  exact (by decide : 2 ≤ 4).trans (h.min y w)

theorem left (h : All.Word K s) : R5Global.Level.Left s := by
  have l := h.wide
  refine ⟨⟨List.ne_nil_of_length_pos (by omega),?_⟩,?_,?_,?_⟩
  · intro a
    obtain ⟨i,u,v⟩ := List.mem_iff_getElem.mp a
    rw [List.length_tail] at u
    have e := lower h (by omega : 1 ≤ i+1) (by omega)
    rw [List.getElem_tail] at v
    rw [num,List.getElem?_eq_getElem (by omega),v] at e
    exact (by decide : ¬2 ≤ 1) e
  · intro e;rw [e] at l;contradiction
  · intro e
    have b := h.min (by omega : 4 ≤ s.length-1) (by omega)
    have f : num s (s.length-1) = 2 := by
      rw [num,← List.getLast?_eq_getElem?,e];rfl
    omega
  · rintro ⟨a,_⟩
    have t : R5Global.Power.tag s = K := by
      rw [R5Global.Power.tag,← List.getElem?_take_of_lt (by decide : 1<5),h.head]
      change K+4-4=K;omega
    have u := a.2.2
    rw [t] at u
    have w : R5Global.Power.high K <+: s := ⟨s.drop 5,by
      rw [show R5Global.Power.high K = s.take 5 from h.head.symm];exact List.take_append_drop _ _⟩
    exact w.le u

theorem in_class (a : Good K p) : R5Global.Power.Narrow p.1 := by
  obtain ⟨y,x,rfl,t⟩ := a
  exact (R5Global.Level.left y).mpr (left (All.word (K:=K) (p:=raw y x) ⟨y,x,rfl,t⟩))


theorem to_old (h : extended.toOrdinary p.1 = some p.2) :
    R5Global.Combined.source.toOrdinary p.1 = some p.2 := by
  rw [R5Global.Combined.source,Translation.merge_iff,R5Global.Nested.base,Translation.merge_iff,
    Translation.merge_iff]
  rcases (extended_iff _ _).mp h with d|d
  · exact .inr (R5Global.Nested.heads_iff.mpr (.inr d))
  left;left
  rw [R5Global.base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  exact .inr (.inl (.inl d))

theorem from_old (c : R5Global.Closure.Core p.1)
    (e : R5Global.Combined.source.toOrdinary p.1 = some p.2) : extended.toOrdinary p.1 = some p.2 := by
  rw [R5Global.Combined.source,Translation.merge_iff] at e
  rcases e with b|b
  · rw [R5Global.Nested.base,Translation.merge_iff,Translation.merge_iff] at b
    rcases b with d|d|d
    · rw [R5Global.base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at d
      rcases d with a|(a|a)|a
      · simp [R5Global.nil,c.1.1] at a
      · exact (extended_iff _ _).mpr (.inr a)
      · exact (retains ((direct_iff _ _).mpr (.inl ((R5Series.Figure.plus_graph _ _).mp a)))).1
      exact (R5Global.Power.cap_skip (p:=p) (f:=R5Global.heads) a c).elim
    · exact (extended_iff _ _).mpr (.inl ((Nest.graph _ _).mp d))
    exact (R5Global.Power.cap_skip (p:=p) (f:=R5Global.Nested.heads) d c).elim
  exact Closure.head_large b

theorem old_iff (c : R5Global.Power.Narrow p.1) :
    R5Global.Power.sums.toOrdinary p.1 = some p.2 ↔ extended.toOrdinary p.1 = some p.2 := by
  rw [R5Global.Power.sums,R5Global.Power.graph]
  exact ⟨fun h => from_old c.1 (R5Global.Power.only _ h c),
    fun h => R5Global.Power.power _ (R5Global.Power.base _ (to_old h))⟩

theorem double_iff (a : Good K p) : R5Global.Power.sums.toOrdinary p.1 = some p.2 ↔
    (∃ k, Reach k p) ∨ ∃ k m, p = Power.row k m := by
  rw [old_iff (in_class a)]
  constructor
  · intro h
    have o := on_double a h
    have f := o.full
    have t := (Common.onFull f).mp h
    rcases t with ⟨k,z⟩|⟨k,rfl⟩|u
    · cases z with
      | start z => exact .inl ⟨k,z⟩
      | attach b _ _ _ => exact (All.no_single a b.wide (Nest.first b _).single).elim
    · rw [← Floor.start_single,← Power.zero_row] at a
      exact (All.no_tip a (good_seed _ _).wide).elim
    exact .inr u
  rintro (⟨k,r⟩|u)
  · exact Common.prior_extended (.inl ⟨_,.start r⟩)
  exact Common.prior_extended (.inr (.inr u))

end R5Translator.Narrow
