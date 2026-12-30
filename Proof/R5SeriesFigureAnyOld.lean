import R5SeriesFigureAnyRead

/-! 全部双裸头后缀与单头程序的精确交集。 -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace R5Series.Figure.All
open R5PointAnchor (code bare)
open Nest (Block)
open Nest.Floor (many single Full)
open Grid (dbl)
open R5Translator (EqualRank stems doubles)
variable {K k j i n m r : ℕ} {p q : Data}

def Old (q : Data) := ∃ K p n, Reach K p ∧ q = many p n

theorem Old.good (h : Old q) : ∃ K, Good K q := by
  obtain ⟨K,p,n,a,rfl⟩ := h
  exact ⟨_,(Nest.Floor.repeats a n).2⟩

theorem Old.full (h : Old q) : Full q := by
  obtain ⟨K,p,n,a,rfl⟩ := h
  exact .inr (.repeatAt a n)

theorem no_single (a : Good K p) (v : 3 ≤ i) (f : (cols p)[i]? = some (bare j)) : False := by
  have y : i < width p := (List.getElem?_eq_some_iff.mp f).1
  have d := f.symm.trans (column a (by omega) y).2.2.2.2
  cases d

theorem no_tip (a : Good K (single p)) (v : 3 ≤ width p) : False := by
  refine no_single a v (j:=width p-1+1) ?_
  rw [Nest.Floor.single_cols,List.getElem?_append_right (show (cols p).length ≤ width p from le_rfl),
    show width p - (cols p).length = 0 from Nat.sub_self _];rfl

theorem common (a : Good K q) : Full q ↔ Old q := by
  refine ⟨fun h => ?_,Old.full⟩
  rcases h with ⟨k,h⟩|h
  · cases h with
    | figure g => exact ⟨_,_,0,g,(Nest.Floor.many_zero _).symm⟩
    | @attach _ j p q b _ _ _ =>
      have f := Nest.first b q
      exact (no_single a f.wide f.single).elim
    | cap =>
      rw [← Nest.Floor.start_single,← Nest.Power.zero_row] at a
      exact (no_tip a (good_seed _ _).wide).elim
    | row n =>
      refine ⟨k,seed k 0,n,.start _,?_⟩
      rw [← (Nest.Floor.repeats (.start _) _).1,Nest.Power.zero_row,Nest.Floor.start_single,Nest.Power.cap_child]
  cases h with
  | repeatAt g n => exact ⟨_,_,n,g,rfl⟩
  | tip g => exact (no_tip a g.good.wide).elim

theorem intersection (p : Data) :
    doubles.toOrdinary p.1 = some p.2 ∧ stems.toOrdinary p.1 = some p.2 ↔ Old p := by
  rw [show doubles.toOrdinary = toOrdinary from rfl,graph,Nest.Floor.full_graph]
  exact ⟨fun ⟨⟨_,a⟩,v⟩ => (common a).mp v,fun h => ⟨h.good,h.full⟩⟩

theorem new_pair (a : Good K p) (f : ¬ Old p) : doubles.toOrdinary p.1 = some p.2 ∧
    doubles.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 ∧ stems.toOrdinary p.1 = none ∧
      stems.toWeak p.2 = none := by
  obtain ⟨v,w,r⟩ := pair a
  refine ⟨v,w,r,?_,?_⟩
  · by_contra h
    obtain ⟨x,t⟩ := Option.ne_none_iff_exists'.mp h
    have e : p.2 = x := (r.identify (stems.sound t)).mp rfl
    subst x;exact f ((intersection _).mp ⟨v,t⟩)
  by_contra h
  obtain ⟨s,t⟩ := Option.ne_none_iff_exists'.mp h
  have y := (stems.inverse _ _).mpr t
  have e : p.1 = s := (r.identify (stems.sound y)).mpr rfl
  subst s;exact f ((intersection _).mp ⟨v,y⟩)

end R5Series.Figure.All
