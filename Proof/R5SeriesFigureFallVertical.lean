import R5SeriesFigureFallWhole

/-! 以弱侧的实际长度为平移量。普通侧前缀宽度可以完全不同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Fall
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Vertical Real)
open Ordinal
open scoped Ordinal
noncomputable section
variable {K j r a m n : ℕ} {y v u w : GeneratedExpr} {x z t d : Cut} {p q s : Data}

namespace Step

theorem down (k : Step K v z y x) {g i} (h : 2 ≤ i) :
    k.mark.peak.down g i (board v).n ↔ g = G ∧ i = 2 := by
  refine ⟨fun b => ⟨(k.mark.basic.bound h b).1,(k.mark.basic.bound h b).2.antisymm h⟩,?_⟩
  rintro ⟨rfl,rfl⟩;exact k.mark.basic.site

theorem equal (k : Step K v z y x) (n : ℕ) : wt 2 (term k.mark.peak n) = R (child x n) := by
  induction n with
  | zero => rw [term_zero,k.over.front,k.base.fixed.eq,R5PointAnchor.double_zero k.col k.base.fixed.ready]
  | succ n ih =>
    have l : Linked (board y) 2 (board v).n := fun {_} u h => k.level.linked u (h.trans k.mark.peak.bound)
    rw [wt_tower k.mark.peak (by decide) (k.over.slice.cross (by decide)) l k.down,k.over.front,
      k.base.fixed.eq,ih,R5PointAnchor.double_step k.col k.base.fixed.ready]

theorem bridge (k : Step K v z y x) (n : ℕ) : Vertical K (board v).n k.mark.peak.down
    (term k.mark.peak n) (term k.mark.peak (n+1)) := by
  let q := k.mark.peak
  have a := q.left
  have f : Attached (term q (n+1)) 2 (board v).n := by
    intro g i j h u l w
    refine ⟨fun e => (k.down h).mp (first_link q l u e h),?_⟩
    rintro ⟨rfl,rfl⟩
    exact links q (by decide) ((k.down le_rfl).mpr ⟨rfl,rfl⟩)
      (fun {_} s t => k.level.linked s (t.trans q.bound)) _ (a.trans_le l) w
  have b := k.over.slice.cross (by decide : 0 < 1)
  have c : Cross (term q n) 2 (board v).n := fun ⦃_ _ _⦄ u v e =>
    ⟨(b.next q le_rfl n u v e).1,by omega⟩
  have d : Cross (term q (n+1)) (board v).n 2 := by
    intro g i j u l e
    rcases lt_or_ge i 2 with h|h
    · exact ⟨(b.next q le_rfl _ h (a.le.trans l) e).1,by decide⟩
    exact ⟨((f h u l (bound e)).mp e).1,by decide⟩
  have r := k.over.slice.real
  refine ⟨r.copy k.over.size _ _,r.copy k.over.size _ _,
    by rw [term_n];exact a.le.trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    by rw [term_cut _ _ a.le,k.level.base],?_,
    k.level.attached.next _ le_rfl _,k.level.attached.next _ le_rfl _,a,f,?_,?_⟩
  · intro _
    have w : (board v).n+1 ≤ border (board v).n 2 (n+1) := by rw [border,Nat.succ_mul];omega
    exact take_eq (((take_same _ _).restrict w).trans (tiles q _).start)
      (by rw [term_n];exact w) q.down_n
  · intro g i j s w u
    rw [mv_shift a.le s,mv_shift a.le (s.trans (Table.lt u).le),mv_slide c u s a.le]
    exact (periodic q n).carry w u
  intro g i j s w u
  have h := s.trans (Table.lt u).le
  apply (periodic q n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift a.le s,mv_unshift a.le h,mv_slide_rev d u s a.le]
  exact u

theorem move (k : Step K v z y x) (g : Index K (raw u t)) (l : R t < R x) :
    ∃ w, Vertical K (board v).n k.mark.peak.down (board u) (board w) ∧ wt 2 (board u) = R t := by
  obtain ⟨n,d⟩ := R5PointAnchor.cofinal l
  obtain ⟨_,_,c,f⟩ := (k.bridge n).descend (d.trans_eq (k.equal n).symm)
  obtain ⟨w,rfl⟩ := c.image
  obtain ⟨b,rfl⟩ := c.real
  obtain rfl := Zero.identified (y:=b) ⟨c.real,c.base,c.attached⟩ g f
  exact ⟨w,c,f⟩

theorem local_rank (k : Step K v z y x) (g : Index K (raw u t)) (l : R t < R x) :
    ∃ w d, raise (raw v z) (raw u t) = raw w d ∧ Index K (raw w d) ∧
      R d = R z * ω ^ R t ∧ R d < R x := by
  obtain ⟨w,c,f⟩ := k.move g l
  obtain ⟨d,e,b,m⟩ := k.ordinary l
  have a : 2 < (board u).n := lt_of_not_ge fun h => g.info.1.ne ((wt_empty h).symm.trans f)
  have h : (board w).take (board v).n = board v := by
    rw [← take_take _ (Nat.le_succ _),c.front a,R5Global.Power.pre k.mark.peak le_rfl,k.over.front]
  have front : OmegaY.Expansion.Dynamics.take w.val (board v).n = v.val := by
    apply code_injective;rw [code_take];exact h
  have num : v.val.val ++ (u.val.val.drop 2).map Nat.succ = w.val.val := by
    rw [← Zero.word c,← show w.val.val.take (board v).n = v.val.val from congrArg Subtype.val front,
      List.take_append_drop]
  have p : R5Global.Level.Slice K (board w) := by
    refine ⟨c.image,?_,c.attached'⟩
    rw [← take_take _ c.wide.le,h,k.base.base]
  refine ⟨w,d,Prod.ext num e,⟨w,d,rfl,?_,?_⟩,b,m⟩
  · rw [b];exact mul_pos ((root_positive _).trans k.base.upper) (opow_pos _ omega0_pos)
  rw [← core,p.rank,wt_power (p.cross (by decide)) c.wide c.exit,h,k.base.fixed.eq,← c.rank,f,b]

end Step

theorem raised (f : Floor K s) (a : Index K q) (h : q.2 < (four s).2) :
    Index K (raise s q) ∧ s.2 < (raise s q).2 ∧ (raise s q).2 < (four s).2 := by
  obtain ⟨v,z,y,x,rfl,e,k⟩ := f.step
  obtain ⟨u,t,rfl,b⟩ := a
  rw [e] at h ⊢
  obtain ⟨w,d,g,r,p,l⟩ := k.local_rank (u:=u) (t:=t) ⟨_,_,rfl,b⟩ ((Nest.rank_lt _ _).mpr h)
  rw [g]
  refine ⟨r,(Nest.rank_lt _ _).mp ?_,(Nest.rank_lt _ _).mp l⟩
  have m := (isNormal_mul_right ((root_positive _).trans k.base.upper)).strictMono
    ((isNormal_opow one_lt_omega0).strictMono b.1)
  rw [p];simpa using m

end
end R5Series.Figure.Gate.Fall
