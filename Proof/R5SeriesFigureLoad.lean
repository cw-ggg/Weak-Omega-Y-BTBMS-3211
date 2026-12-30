import R5SeriesFigureBase

/-! 取相邻两代的指数区域，经局部良基下降将较低的同层配对放入指数。 -/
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
variable {K j m n : ℕ} {x z t : Cut} {y u v : GeneratedExpr} {p q : Data}

namespace Bar
theorem bridge (b : Bar K j y x) (n : ℕ) : Vertical K (j+2) b.mark.down
    (term b.mark n) (term b.mark (n+1)) := by
  have l := b.wide
  let q := b.mark
  have a := q.left
  have f : Attached (term q (n+1)) 2 (j+2) := by
    intro g i k h u v w
    refine ⟨fun e => (b.down h).mp (first_link q v u e h),?_⟩
    rintro ⟨rfl,rfl⟩
    exact links q (by decide) ((b.down le_rfl).mpr ⟨rfl,rfl⟩)
      (fun {_} s t => b.level.linked s (t.trans q.bound)) _ (a.trans_le v) w
  have c : Cross (term q n) 2 (j+2) := fun ⦃_ _ _⦄ u v e =>
    ⟨(b.cross.next q le_rfl n u v e).1,by omega⟩
  have d : Cross (term q (n+1)) (j+2) 2 := by
    intro g i k u v e
    rcases lt_or_ge i 2 with h|h
    · exact ⟨(b.cross.next q le_rfl _ h (a.le.trans v) e).1,by decide⟩
    exact ⟨((f h u v (bound e)).mp e).1,by decide⟩
  have r : Real (board y) := ⟨y,rfl⟩
  refine ⟨r.copy b.size _ _,r.copy b.size _ _,
    by rw [term_n];exact a.le.trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    by rw [term_cut _ _ a.le,← take_take _ (by decide : 2 ≤ 5),b.level.front,begin2 (by omega : 1 ≤ K+2)],
    ?_,b.level.attached.next _ le_rfl _,b.level.attached.next _ le_rfl _,by omega,f,?_,?_⟩
  · intro _
    have w : j+2+1 ≤ border (j+2) 2 (n+1) := by rw [border,Nat.succ_mul];omega
    exact take_eq (((take_same _ _).restrict w).trans (tiles q _).start)
      (by rw [term_n];exact w) q.down_n
  · intro g i k s w u
    rw [mv_shift a.le s,mv_shift a.le (s.trans (lt u).le),mv_slide c u s a.le]
    exact (periodic q n).carry w u
  intro g i k s w u
  have h := s.trans (lt u).le
  apply (periodic q n).reflect
  · rw [term_n] at w ⊢;unfold border at *;rw [Nat.succ_mul] at w;unfold mv;split <;> omega
  rw [mv_unshift a.le s,mv_unshift a.le h,mv_slide_rev d u s a.le]
  exact u

theorem place (b : Bar K j y x) (l : Inner K v z) (h : R z < R x) :
    ∃ u, ∃ t : Cut, Vertical K (j+2) b.mark.down (board v) (board u) ∧
      code t = Socket.out (code (child x 0)).columns 0 (code z) ∧ R t < R x := by
  obtain ⟨n,a⟩ := R5PointAnchor.cofinal h
  obtain ⟨u,c⟩ := (b.bridge n).receive l (a.trans_eq (b.equal n).symm)
  have w := b.wide
  obtain ⟨t,d,f⟩ := Rows.shrink (by rw [b.count];omega) (b.step n) a
  have ne : code x ≠ .nil := by simp [b.col]
  exact ⟨u,t,c,f,d.trans_lt (R5PointAnchor.smaller ne _)⟩

theorem orig (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u)) :
    (board u).take (j+2) = (board y).take (j+2) := by
  have a := l.wide
  rw [← take_take _ (Nat.le_succ (j+2)),c.front (by omega)]
  exact take_eq (b.mark.down_same.trans (take_same _ _).symm)
    (by rw [Peak.down_n];omega) (by rw [take_n,b.size];omega)

theorem result (b : Bar K j y x) (l : Inner K v z)
    (c : Vertical K (j+2) b.mark.down (board v) (board u))
    (f : code t = Socket.out (code (child x 0)).columns 0 (code z)) : Inner K u t := by
  have w := b.wide
  have e := b.orig l c
  refine ⟨?_,?_,c.attached',?_,b.clear l.ready f⟩
  · have eq : OmegaY.Expansion.Dynamics.take u.val 4 = OmegaY.Expansion.Dynamics.take y.val 4 := by
      apply code_injective
      rw [code_take,code_take];change (board u).take 4 = (board y).take 4
      rw [← take_take _ (by omega : 4 ≤ j+2),e,take_take _ (by omega)]
    exact (congrArg Subtype.val eq).trans b.level.inner.front
  · intro i h g
    rcases lt_or_ge i (j+2) with a|a
    · have d := b.level.linked h (by rw [b.size];omega)
      exact (take_bit.mp (e.symm ▸ (take_bit.mpr ⟨a,d⟩) : (board u).take (j+2) G 2 i)).2
    exact (c.exit le_rfl (by omega) a g).mpr ⟨rfl,rfl⟩
  have d := b.equal 0
  rw [term_zero] at d
  have h : Cross (board u) 2 1 :=
    fun ⦃_ _ _⦄ a b r => ⟨((c.attached' (Nat.zero_le _) a b (bound r)).mp r).1,by decide⟩
  rw [wt_power h c.wide c.exit,e,d,← c.rank,l.eq,b.rank f]

end Bar
end
end R5Series.Figure.Nest.Power
