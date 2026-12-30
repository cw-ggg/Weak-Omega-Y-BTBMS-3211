import R5PowersOrd
/-! 零号双头允许宽度一，且不要求前缀本身是双头图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Global.Layers.Powers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code duo)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Series.Figure (Data raw)
open R5Series.Figure.Gate (Index Short)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (Over four raise)
open R5Series.Figure.Nest (Vertical Real)
open Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {K j : ℕ} {y v u w : GeneratedExpr} {x z t d : Cut} {p q : Data}

structure Door (K : ℕ) (v : GeneratedExpr) (z : Cut) (y : GeneratedExpr) (x : Cut) : Prop where
  start : Index K (raw v z)
  base : Level.Slice K (board v)
  value : wt 2 (board v) = R z
  clean : Clean v.val.val
  outer : Ordinary.Clean z
  over : Over K (board y) (board v)
  mark : Grid.Stamp (board y) (board v).n 2 2
  col : code x = (code z).snoc duo

namespace Door

theorem rank (k : Door K v z y x) : R x = epsilonAbove (R z) := by
  obtain ⟨b,s⟩ := recurs k.outer k.col
  have o := k.start.info.1
  have p := Power.logarithm o (Ordinary.clean_iff _ |>.mp k.outer).2
  have m : R5PointAnchor.Live (code x) := ⟨_,_,_,_,k.col⟩
  have h := R5PointAnchor.rank_limit m
  apply le_antisymm
  · rw [h];apply Ordinal.iSup_le;intro n;apply le_of_lt
    have f := epsilonAbove_fixed (R z)
    have g : IsPrincipal (· + ·) (epsilonAbove (R z)) := f ▸ isPrincipal_add_omega0_opow _
    induction n with
    | zero => rw [b];exact epsilonAbove_lt _
    | succ n ih =>
      rw [s,← p,← opow_add,p]
      exact ((isNormal_opow one_lt_omega0).strictMono (g ((log_le_self _ _).trans_lt (epsilonAbove_lt _)) ih)).trans_eq f
  apply epsilonAbove_le
  · simpa only [b] using R5PointAnchor.smaller m.ne 0
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  rw [h,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le;intro n
  apply le_trans _ (Ordinal.le_iSup _ (n+1))
  rw [s];exact Ordinal.le_mul_right _ o

theorem down (k : Door K v z y x) {g i} (h : 2 ≤ i) :
    k.mark.peak.down g i (board v).n ↔ g = G ∧ i = 2 := by
  refine ⟨fun b => ⟨(k.mark.basic.bound h b).1,(k.mark.basic.bound h b).2.antisymm h⟩,?_⟩
  rintro ⟨rfl,rfl⟩;exact k.mark.basic.site

theorem equal (k : Door K v z y x) (n : ℕ) : wt 2 (term k.mark.peak n) = R (child x n) := by
  induction n with
  | zero => rw [term_zero,k.over.front,k.value,(recurs k.outer k.col).1]
  | succ n ih =>
    have l : Linked (board y) 2 (board v).n := by
      intro i u h;exact (k.over.same h).mp (Figure.Gate.Zero.linked k.base k.clean u h)
    rw [wt_tower k.mark.peak (by decide) (k.over.slice.cross (by decide)) l k.down,k.over.front,
      k.value,ih,(recurs k.outer k.col).2]

theorem bridge (k : Door K v z y x) (n : ℕ) : Vertical K (board v).n k.mark.peak.down
    (term k.mark.peak n) (term k.mark.peak (n+1)) := by
  let q := k.mark.peak
  have a := q.left
  have f : Attached (term q (n+1)) 2 (board v).n := by
    intro g i j h u l w
    refine ⟨fun e => (k.down h).mp (first_link q l u e h),?_⟩
    rintro ⟨rfl,rfl⟩
    exact links q (by decide) ((k.down le_rfl).mpr ⟨rfl,rfl⟩)
      (fun {_} s t => (k.over.same t).mp (Figure.Gate.Zero.linked k.base k.clean s t)) _ (a.trans_le l) w
  have b := k.over.slice.cross (by decide : 0 < 1)
  have c : Cross (term q n) 2 (board v).n := fun ⦃_ _ _⦄ u v e =>
    ⟨(b.next q le_rfl n u v e).1,by omega⟩
  have d : Cross (term q (n+1)) (board v).n 2 := by
    intro g i j u l e
    rcases lt_or_ge i 2 with h|h
    · exact ⟨(b.next q le_rfl _ h (a.le.trans l) e).1,by decide⟩
    exact ⟨((f h u l (Table.bound e)).mp e).1,by decide⟩
  have r := k.over.slice.real
  refine ⟨r.copy k.over.size _ _,r.copy k.over.size _ _,
    by rw [term_n];exact a.le.trans (border_ge _ _ _),
    by rw [term_n,term_n,border,border,Nat.succ_mul];omega,
    by rw [term_cut _ _ a.le,k.over.slice.base],?_,
    k.over.slice.attached.next _ le_rfl _,k.over.slice.attached.next _ le_rfl _,a,f,?_,?_⟩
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

theorem move (k : Door K v z y x) (g : Index K (raw u t)) (l : R t < R x) :
    ∃ w, Vertical K (board v).n k.mark.peak.down (board u) (board w) ∧ wt 2 (board u) = R t := by
  obtain ⟨n,d⟩ := R5PointAnchor.cofinal l
  obtain ⟨_,_,c,f⟩ := (k.bridge n).descend (d.trans_eq (k.equal n).symm)
  obtain ⟨w,rfl⟩ := c.image
  obtain ⟨b,rfl⟩ := c.real
  obtain rfl := Figure.Gate.Zero.identified (y:=b) ⟨c.real,c.base,c.attached⟩ g f
  exact ⟨w,c,f⟩

theorem local_rank (k : Door K v z y x) (g : Index K (raw u t)) (l : R t < R x) :
    ∃ w d, raise (raw v z) (raw u t) = raw w d ∧ Index K (raw w d) ∧
      R d = R z * ω ^ R t ∧ R d < R x := by
  obtain ⟨w,c,f⟩ := k.move g l
  obtain ⟨d,e,b,m⟩ := ordinary k.outer k.col l
  have a : 2 < (board u).n := lt_of_not_ge fun h => g.info.1.ne ((wt_empty h).symm.trans f)
  have h : (board w).take (board v).n = board v := by
    rw [← take_take _ (Nat.le_succ _),c.front a,R5Global.Power.pre k.mark.peak le_rfl,k.over.front]
  have front : OmegaY.Expansion.Dynamics.take w.val (board v).n = v.val := by
    apply code_injective;rw [code_take];exact h
  have num : v.val.val ++ (u.val.val.drop 2).map Nat.succ = w.val.val := by
    rw [← Figure.Gate.Zero.word c,← show w.val.val.take (board v).n = v.val.val from congrArg Subtype.val front,
      List.take_append_drop]
  have p : R5Global.Level.Slice K (board w) := by
    refine ⟨c.image,?_,c.attached'⟩
    rw [← take_take _ c.wide.le,h,k.base.base]
  refine ⟨w,d,Prod.ext num e,⟨w,d,rfl,?_,?_⟩,b,m⟩
  · rw [b];exact mul_pos k.start.info.1 (opow_pos _ omega0_pos)
  rw [← core,p.rank,wt_power (p.cross (by decide)) c.wide c.exit,h,k.value,← c.rank,f,b]

theorem eq (k : Door K v z y x) : four (raw v z) = raw y x := by
  have e : v.val.val = y.val.val.take (board v).n := by
    change v.val.val = (OmegaY.Expansion.Dynamics.take y.val (board v).n).val
    apply congrArg Subtype.val
    apply code_injective;rw [code_take];exact k.over.front.symm
  have l : y.val.val.length = (board v).n+1 := (code_n _).symm.trans k.over.size
  have f : Figure.Digit.Base y.val := fun {_ _} b => (k.over.slice.cross (by decide : 0 < 1) (Table.lt b) le_rfl b).1
  have m := Figure.All.initial (s:=y.val) l k.mark f
  rw [Figure.Gate.top_two k.over.slice.attached (k.mark.peak.left.trans k.mark.peak.bound)] at m
  have h := Figure.All.take_digit (by omega : (board v).n < y.val.val.length)
  rw [← l,List.take_length,m] at h
  refine Prod.ext ?_ (Figure.All.cols_inj (p:=four (raw v z)) (q:=raw y x) ?_)
  · change v.val.val ++ [4] = _;rw [e];exact h.symm
  rw [Figure.Gate.Fall.four_cols];change _ = (code x).columns;rw [k.col,TBMS.Native.Expr.columns];rfl

end Door
end
end R5Global.Layers.Powers
