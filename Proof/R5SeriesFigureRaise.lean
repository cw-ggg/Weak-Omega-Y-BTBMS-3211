import R5SeriesFigureLoad

/-! 指数区间的原始转写和任意代入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Nest.Power
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open Affine (num num_take)
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {K j i m n : ℕ} {x z t : Cut} {y u v : GeneratedExpr} {p q : Data}

namespace Bar
theorem word (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u)) :
    u.val.val.take (j+2) = y.val.val.take (j+2) ∧
    num y.val.val (j+2) = num u.val.val (j+2)+1 := by
  have a := l.wide
  have f := c.front (by omega)
  obtain ⟨s,w,h,m,d⟩ := Affine.reduce (s:=y.val) ((code_n _).symm.trans b.size) b.mark
  have e : OmegaY.Expansion.Dynamics.take u.val (j+2+1) = s := by
    apply code_injective;rw [code_take,h];exact f
  have t : u.val.val.take (j+2+1) = s.val := congrArg Subtype.val e
  refine ⟨?_,by rw [d,← t,num_take _ (Nat.lt_succ_self _)]⟩
  have q : OmegaY.Expansion.Dynamics.take u.val (j+2) = OmegaY.Expansion.Dynamics.take y.val (j+2) := by
    apply code_injective
    rw [code_take,code_take]
    change (board u).take _ = (board y).take _
    rw [← take_take _ (Nat.le_succ (j+2)),f]
    exact take_eq (b.mark.down_same.trans (take_same _ _).symm)
      (by rw [Peak.down_n];omega) (by rw [take_n,b.size];omega)
  exact congrArg Subtype.val q

theorem digit (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u))
    (w : 2+i < v.val.val.length) :
    num u.val.val (j+2+i) = num v.val.val (2+i) + num y.val.val (j+2) - 3 := by
  have r := (b.word l c).2
  have a : num v.val.val 2 = 2 := l.header
  have s : num v.val.val (2+i) + num u.val.val (j+2) =
      num u.val.val (j+2+i) + num v.val.val 2 := by
    rcases (Nat.zero_le i).eq_or_lt with rfl|m
    · rw [Nat.add_zero,Nat.add_zero,Nat.add_comm]
    have g := l.linked (by omega : 2 < 2+i) (by rw [board,code_n];exact w)
    have t := Affine.translate (s:=v.val) (t:=u.val) c.left c.right c.forward c.back
      (by decide) (by omega) g
    rw [mv_add le_rfl,at_mv] at t
    exact t
  omega

theorem mount (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u)) :
    mountY j y.val.val v.val.val = u.val.val := by
  have w : y.val.val.length = j+2+1 := (code_n _).symm.trans b.size
  have e : (y.val.val.take (j+2)).length = j+2 := by rw [List.length_take,w];omega
  have a := l.wide
  have d := c.len
  rw [board,code_n] at a
  rw [board,code_n,board,code_n] at d
  unfold OmegaY.Normalization.Scale.len at a d
  have r : (mountY j y.val.val v.val.val).length = u.val.val.length := by
    rw [mountY,Affine.step,List.length_append,List.length_map,List.length_drop,e];omega
  apply List.ext_getElem r
  intro i s g
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem s,← List.getElem?_eq_getElem g,mountY,Affine.step]
  rcases lt_or_ge i (j+2) with m|m
  · rw [List.getElem?_append_left (by omega),← (b.word l c).1,List.getElem?_take_of_lt m]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  have o : 2+k < v.val.val.length := by omega
  have z := b.digit l c o
  rw [num,num,List.getElem?_eq_getElem g,List.getElem?_eq_getElem o] at z
  rw [List.getElem?_append_right (by omega),e,Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_drop,List.getElem?_eq_getElem o,List.getElem?_eq_getElem g,Option.map_some]
  exact congrArg some z.symm

theorem raw_join (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u))
    (f : code t = Socket.out (code (child x 0)).columns 0 (code z)) :
    join j (raw y x) (raw v z) = raw u t :=
  Prod.ext (b.mount l c) (R4Validity.enc_injective ((b.code_join l.ready).trans f.symm))

end Bar

theorem grow (s : Local K q) (h : q.2 < (row K m).2) :
    Local K (join (2+m) (row K m) q) ∧ (join (2+m) (row K m) q).2 < (row K m).2 := by
  obtain ⟨v,z,rfl,l⟩ := s
  rw [raw_row] at h ⊢
  have b := bar K m
  obtain ⟨u,t,c,f,r⟩ := b.place l ((rank_lt _ z).mpr h)
  rw [b.raw_join l c f]
  exact ⟨⟨_,_,rfl,b.result l c f⟩,(rank_lt _ _).mp r⟩

theorem successor (K m n : ℕ) :
    next (row K m) (n+1) = join (2+m) (row K m) (next (row K m) n) := by
  have t := children K m n
  rw [raw_row,raw_next] at t
  rw [raw_row,raw_next,raw_next]
  have b := bar K m
  apply (b.raw_join t.info _ (b.step n)).symm
  rw [native _ b.size b.mark,native _ b.size b.mark]
  exact b.bridge n

end
end R5Series.Figure.Nest.Power
