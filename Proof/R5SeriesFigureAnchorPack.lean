import R5SeriesFigureAnchorRaw

/-! 输入仅要求局部指数关系。输出是整秩相等的一对实际生成式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Level Bridge Matched)
open Affine (num num_take)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K j r n i : ℕ} {y u v : GeneratedExpr} {x t z : Cut} {p q : Data}

namespace Anchor

theorem front (a : Anchor K j r y x) (c : Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u))
    (w : 2 < (board v).n) : u.val.val.take (j+2) = y.val.val.take (j+2) := by
  apply congrArg Subtype.val (α:=OmegaY.Expansion.Dynamics.Expr)
    (a₁:=OmegaY.Expansion.Dynamics.take u.val (j+2)) (a₂:=OmegaY.Expansion.Dynamics.take y.val (j+2))
  apply code_injective
  rw [code_take,code_take];exact a.start c w

theorem digit (a : Anchor K j r y x) (c : Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u))
    (w : 2+i < v.val.val.length) :
    num u.val.val (j+2+i) = num v.val.val (2+i) + num y.val.val (j+2)-3 := by
  have f := Move.value (s:=v.val) (t:=u.val) c.attached c.exit c.forward c.back c.len
    (by omega : 2 ≤ 2+i) w
  have t := a.earlier
  have g := a.front c (by rw [board,code_n,OmegaY.Normalization.Scale.len];omega)
  have e := a.shape_at.digits
  change num y.val.val (j+2) = num y.val.val (r+2)+2 at e
  rw [mv_add le_rfl,at_mv,← num_take _ (by omega : r+2 < j+2),g,num_take _ (by omega)] at f
  omega

theorem mount (a : Anchor K j r y x) (c : Bridge K (j+2) (r+2) a.mark.peak.down (board v) (board u))
    (w : 2 < (board v).n) : Affine.step j y.val.val v.val.val = u.val.val := by
  have z : y.val.val.length = j+2+1 := (code_n _).symm.trans a.size
  have e : (y.val.val.take (j+2)).length = j+2 := by rw [List.length_take,z];omega
  have g := a.front c w
  have d := c.len
  rw [board,code_n,OmegaY.Normalization.Scale.len] at w
  rw [board,code_n,OmegaY.Normalization.Scale.len,board,code_n,OmegaY.Normalization.Scale.len] at d
  have h : (Affine.step j y.val.val v.val.val).length = u.val.val.length := by
    rw [Affine.step,List.length_append,List.length_map,List.length_drop,e];omega
  apply List.ext_getElem h
  intro i l b
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem l,← List.getElem?_eq_getElem b,Affine.step]
  rcases lt_or_ge i (j+2) with k|k
  · rw [List.getElem?_append_left (by omega),← g,List.getElem?_take_of_lt k]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le k
  have o : 2+i < v.val.val.length := by omega
  have z := a.digit c o
  rw [num,num,List.getElem?_eq_getElem b,List.getElem?_eq_getElem o] at z
  rw [List.getElem?_append_right (by omega),e,Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_drop,List.getElem?_eq_getElem o,List.getElem?_eq_getElem b,Option.map_some]
  exact congrArg some z.symm

theorem real (a : Anchor K j r y x) (g : 0 < R z) (h : R z < R x) :
    ∃ v, Index K (raw v z) ∧ Matched K (pack j r (raw y x) (raw v z)) ∧
      placeB j r x.val.val z.val.val < x.val.val := by
  obtain ⟨v,u,t,b,c,o,l,m⟩ := a.place g h
  have w : 2 < (board v).n := by
    by_contra! f
    rw [wt_empty f] at m;exact g.ne m
  have e : pack j r (raw y x) (raw v z) = raw u t :=
    Prod.ext (a.mount c w) (R4Validity.enc_injective ((place_code a z).trans o.symm))
  refine ⟨_,b,?_,?_⟩
  · rw [e];exact ⟨_,_,rfl,a.result c w m o⟩
  exact (congrArg Prod.snd e).trans_lt ((Nest.rank_lt _ _).mp l)

end Anchor

theorem occupy (a : Roof K j r p) (g : 0 < r) (b : Index K q) (h : q.2 < p.2) :
    Matched K (pack j r p q) ∧ (pack j r p q).2 < p.2 := by
  obtain ⟨y,x,rfl,d⟩ := anchor a g
  obtain ⟨v,z,rfl,b⟩ := show ∃ v z, q = raw v z ∧ Index K (raw v z) from by
    obtain ⟨v,z,e,f⟩ := b;exact ⟨_,_,e,_,_,rfl,f⟩
  obtain ⟨v',b',m,l⟩ := d.real b.info.1 ((Nest.rank_lt x z).mpr h)
  have eq : raw v z = raw v' z := Prod.ext ((b.equal b').mpr rfl) rfl
  rw [eq];exact ⟨m,l⟩

end
end R5Series.Figure.Gate
