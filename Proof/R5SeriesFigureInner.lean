import R5SeriesFigureLocal

/-! 允许内层仅有局部等秩，即使外部生成词单独翻译时须更改下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Nest
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Affine (num num_take)
variable {K j i : ℕ} {y u v : GeneratedExpr} {x z : Cut} {p q : Data}


open TBMSY.BTBMS.NER.Raw
noncomputable section
theorem Host.inner_place (b : Host K j y x) (l : Inner K v z) (h : R z < R x) :
    ∃ u, ∃ t : Cut, Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u) ∧
      code t = Socket.out ((code x).columns.take j) (j-1) (code z) ∧ R t < R x := by
  obtain ⟨n,a⟩ := R5PointAnchor.cofinal h
  obtain ⟨u,c⟩ := (b.bridge n).receive l (a.trans_eq (b.fixed n).eq.symm)
  have w := b.wide
  obtain ⟨t,d,f⟩ := Rows.shrink (by rw [b.count];omega) (b.next_code n) a
  have ne : code x ≠ .nil := by
    intro g;have s := b.len;rw [g,TBMS.Native.Expr.columns] at s;contradiction
  exact ⟨u,t,c,f,d.trans_lt (R5PointAnchor.smaller ne _)⟩

theorem Host.inner_result {t : Cut} (b : Host K j y x) (l : Inner K v z)
    (c : Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u))
    (f : code t = Socket.out ((code x).columns.take j) (j-1) (code z)) : Level K (board u) t := by
  have a := l.wide
  have h := b.wide
  have d := c.len
  have e : (board u).take (j+2) = (board y).take (j+2) := by
    rw [← take_take _ (Nat.le_succ (j+2)),c.front (by omega)]
    exact take_eq (b.mark.peak.down_same.trans (take_same _ _).symm)
      (by rw [Peak.down_n];omega) (by rw [take_n,b.size];omega)
  obtain ⟨P,m,g⟩ := b.site
  have a0 := Grid.Trace.part (A:=board u) (by omega : j+2 ≤ (board u).n)
    (by rw [e];exact m) c.exit g (c.rank.symm.trans l.eq)
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ j+2),e,take_take _ (by omega),b.shape.beginY],
    a0.chain,c.attached',Grid.solve _ a0 (by rw [f,Socket.out_cols])⟩
theorem Host.inner_word (b : Host K j y x) (l : Inner K v z)
    (c : Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u)) :
    u.val.val.take (j+2) = y.val.val.take (j+2) ∧
    num y.val.val (j+2) = num u.val.val (j+2)+1 := by
  have a := l.wide
  have f := c.front (by omega)
  obtain ⟨s,w,h,m,d⟩ := Affine.reduce (s:=y.val) ((code_n _).symm.trans b.size) b.mark.peak
  have e : OmegaY.Expansion.Dynamics.take u.val (j+2+1) = s := by
    apply code_injective;rw [code_take,h];exact f
  have t : u.val.val.take (j+2+1) = s.val := congrArg Subtype.val e
  refine ⟨?_,by rw [d,← t,num_take _ (Nat.lt_succ_self _)]⟩
  have q : OmegaY.Expansion.Dynamics.take u.val (j+2) = OmegaY.Expansion.Dynamics.take y.val (j+2) := by
    apply code_injective
    rw [code_take,code_take]
    change (board u).take _ = (board y).take _
    rw [← take_take _ (Nat.le_succ (j+2)),f]
    exact take_eq (b.mark.peak.down_same.trans (take_same _ _).symm)
      (by rw [Peak.down_n];omega) (by rw [take_n,b.size];omega)
  exact congrArg Subtype.val q

theorem Host.inner_digit (b : Host K j y x) (l : Inner K v z)
    (c : Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u))
    (w : 2+i < v.val.val.length) :
    num u.val.val (j+2+i) = num v.val.val (2+i) + num y.val.val (j+2) - 3 := by
  have r := (b.inner_word l c).2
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

theorem Host.inner_mount (b : Host K j y x) (l : Inner K v z)
    (c : Bridge K (j+2) (j+1) b.mark.peak.down (board v) (board u)) :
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
  · rw [List.getElem?_append_left (by omega),← (b.inner_word l c).1,List.getElem?_take_of_lt m]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  have o : 2+k < v.val.val.length := by omega
  have z := b.inner_digit l c o
  rw [num,num,List.getElem?_eq_getElem g,List.getElem?_eq_getElem o] at z
  rw [List.getElem?_append_right (by omega),e,Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_drop,List.getElem?_eq_getElem o,List.getElem?_eq_getElem g,Option.map_some]
  exact congrArg some z.symm

theorem inner_insert (a : Last j p) (r : tierY p.1 = K) (s : Local K q) (h : q.2 < p.2) :
    Matched K (plug j p q) ∧ (plug j p q).2 < p.2 := by
  obtain ⟨y,x,rfl,b⟩ := host a r
  obtain ⟨v,z,rfl,l⟩ := s
  obtain ⟨u,t,c,f,m⟩ := b.inner_place l ((rank_lt x z).mpr h)
  have e : plug j (raw y x) (raw v z) = raw u t :=
    Prod.ext (b.inner_mount l c) (R4Validity.enc_injective ((mount_code b l.ready).trans f.symm))
  rw [e]
  exact ⟨⟨u,t,rfl,b.inner_result l c f⟩,(rank_lt x t).mp m⟩

end
end R5Series.Figure.Nest
