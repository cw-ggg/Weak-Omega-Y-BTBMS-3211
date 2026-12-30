import R5SeriesFigureGatePrefix

/-! 单头部分和旧程序的精确交集。 -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes stems)
open Affine (num)
open All (first erase Bare Gap)
open R5PointAnchor (bare)
open Grid (dbl)
open Nest.Floor (single many)
variable {p q t : Data} {K k i j N r n : ℕ}

def Old (p : Data) := ∃ K q, Reach K q ∧ p = single q

theorem erased (a : Last i p) : single (cut p i) = erase p i := by
  have v := Nest.Floor.previous a
  have w := (Nest.LastSize a).2
  have u : (p.1.take (i+2)).getLast?.getD 0 = num p.1 (i+1) := by
    rw [List.getLast?_eq_getElem?,Nest.prefix_len a,show i+2-1=i+1 by omega,
      List.getElem?_take_of_lt (by omega)];rfl
  rw [single,erase,All.dropB,All.left_dbl a.mark,v,cut,BTBMS.Tree.cols,List.length_take,w,
    min_eq_left (by omega),u];rfl

theorem Old.dom (h : Old p) : Domain p := by
  obtain ⟨K,t,a,rfl⟩ := h
  obtain ⟨q,b,g,e⟩ := Nest.Floor.extend a
  have d := b.wide
  refine ⟨K,width t,_,q,⟨g.good,d,b.len,b.mark⟩,by omega,?_⟩
  conv => lhs;rw [← e]
  exact erased b

theorem Old.full (h : Old p) : Nest.Floor.Full p := by
  obtain ⟨K,t,a,rfl⟩ := h
  exact .inr (.tip a)

theorem row_good (K n : ℕ) : Good K (Nest.Power.row K n) := by
  have g := (Nest.Floor.repeats (.start (K:=K) 0) n)
  have b := g.2
  rw [← g.1,Nest.Power.zero_row,Nest.Floor.start_single,Nest.Power.cap_child] at b;exact b

theorem End.excludes (h : End K i p) (g : Good k p) : False := by
  obtain ⟨r,a⟩ := h.bare
  exact All.no_single g h.left.wide a.col

theorem End.no_inner (h : End K i p) (d : Nest.First j p) (w : j+2 ≤ width p) : False := by
  have e := h.right
  have b := (Nest.Floor.wide p).trans e.len
  obtain ⟨_,_,f⟩ := e.shape j d.wide (by omega)
  change (cols p)[j]? = _ at f
  have t := d.single.symm.trans f;cases t

theorem End.common (h : End K i p) : Nest.Floor.Full p ↔ Old p := by
  refine ⟨?_,Old.full⟩
  rintro (⟨k,a⟩|b)
  · cases a with
    | figure g => exact (h.excludes g.good).elim
    | row n => exact (h.excludes (row_good _ n)).elim
    | cap => exact ⟨k,_,.start 0,by rw [Nest.Power.zero_row,Nest.Floor.start_single]⟩
    | @attach _ j p q b r w t =>
      exfalso
      apply h.no_inner (Nest.first b q)
      rw [Nest.Floor.wide]
      exact (Nat.add_le_add_left w.inner.columns.1 j).trans_eq ((Nest.Axis.site b r).measure w.inner).symm
  cases b with
  | tip a => exact ⟨_,_,a,rfl⟩
  | repeatAt a n => exact (h.excludes (Nest.Floor.repeats a n).2).elim

theorem intersection (p : Data) : lanes.toOrdinary p.1 = some p.2 ∧ stems.toOrdinary p.1 = some p.2 ↔
    All.Old p ∨ Old p := by
  rw [full_graph,Nest.Floor.full_graph]
  constructor
  · rintro ⟨⟨_,a⟩|⟨_,_,a⟩,v⟩
    · exact .inl ((All.common a).mp v)
    exact .inr (a.common.mp v)
  rintro (h|h)
  · exact ⟨.inl h.good,h.full⟩
  exact ⟨.inr h.dom,h.full⟩

end R5Series.Figure.Gate
