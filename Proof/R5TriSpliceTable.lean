import R5TriSpliceCut
import R5TriGeomRoot
import R5TriMarksBase
import R5TriTail

namespace R5TriSplice
open OmegaY YNext YNext.TreeBook R5TriFrame R5TriGeom IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock
open OmegaY.PTO (old_lt old_ge old_cut old_strict)
open R5TriMarks (build)
noncomputable section
variable {F H : Frame} {M : Marks} {K c u x y d m : ℕ} {s t b : Row} {X : Diagram}
  {v : ℕ → ℕ} {k : Block}

def join (M L : Marks) (c u : ℕ) : Marks where
  A x := if x < u then M.A x else L.A (x-(u-c))
  B x := if x < u then M.B x else L.B (x-(u-c))
  starA x := if x < u then M.starA x else L.starA (x-(u-c))
  starB x := if x < u then M.starB x else L.starB (x-(u-c))

namespace Vertical
variable (g : Vertical F H K c u b M k) (S : Segments F H c)
local notation "D" => paste F H c u b
local notation "f" => OmegaY.PTO.old c u
local notation "L" => build S k M
local notation "N" => join M L c u
include g

theorem lower (i : In F u t) (p : t < b) :
    (L).A c t = M.A u t ∧ (L).B c t = M.B u t := by
  obtain ⟨s,m,h⟩ := S.cover ((g.align.same_leaf p.le).mpr i)
  have q := (S.later h).trans_lt p
  have z := (root_interval g.align S g.table g.stage g.first
    (List.prefix_refl _) g.control m q).2.2 _ h
  rw [R5TriMarks.atA S k M le_rfl m h]
  refine ⟨z.1,?_⟩
  by_cases e : t = S.last c s
  · rw [e,R5TriMarks.last S k M le_rfl m]
    obtain ⟨d,_,a⟩ := g.align.orig.follow g.align.old m
    rw [g.pairB a q,Marks.prior,prev_last g.align S a q]
  rw [R5TriMarks.atB S k M le_rfl m h e]
  exact z.2

theorem pull_eq : pull N f = L := by
  have a (x : ℕ) : (N).A (f x) = (L).A x ∧ (N).B (f x) = (L).B x ∧
      (N).starA (f x) = (L).starA x ∧ (N).starB (f x) = (L).starB x := by
    rcases lt_or_ge x c with l|l
    · obtain ⟨e,h,k,z⟩ := R5TriMarks.frozen S k M l
      simp only [join,old_lt l,if_pos (l.trans g.align.cu),e,h,k,z,and_self]
    have h := g.align.ahead l
    rw [old_ge l] at h
    simp only [join,if_neg h.not_gt,old_ge l,Nat.add_sub_cancel,and_self]
  unfold pull
  rw [show (N).A ∘ f = (L).A from funext fun x => (a x).1,
      show (N).B ∘ f = (L).B from funext fun x => (a x).2.1,
      show (N).starA ∘ f = (L).starA from funext fun x => (a x).2.2.1,
      show (N).starB ∘ f = (L).starB from funext fun x => (a x).2.2.2]

theorem copy (y : ℕ) : Copy H D L N f y := by
  have q := right_copy g.align N y
  rwa [g.pull_eq S] at q

theorem fixed : Fixed F M N u b := by
  have a := g.copy S c
  have e := a.A c le_rfl
  have h := a.B c le_rfl
  rw [OmegaY.PTO.old_cut g.align.cu] at e h
  refine ⟨fun _ l => if_pos l,fun _ l => if_pos l,fun _ l => if_pos l,fun _ l => if_pos l,
    ?_,fun _ i p => ?_,fun _ i p => ?_,?_⟩
  · rw [h,R5TriMarks.head S k M le_rfl g.align.old,g.head]
  · rw [e]; exact (g.lower S i p).1
  · rw [h]; exact (g.lower S i p).2
  have m := (g.align.orig.shape g.align.edge).2.2.1
  have q := R5TriMarks.first S k M le_rfl m
  rw [S.root m] at q
  rw [e,q]; exact g.old_cut

theorem join_gap (a : Layout K F (out k) M) (l : x < y) (j : y < (D).width) :
    (N).starB x < (N).B y 0 ∧ Under (out k) ((N).starB x) ((N).B y 0) := by
  have p := g.fixed S
  rcases lt_or_ge y u with e|e
  · rw [p.sb _ (l.trans e),p.B _ e]
    exact a.gap l (e.trans g.align.uw)
  obtain ⟨z,m,rfl⟩ := g.align.tail_pos e
  have w : z < F.width := by rw [old_ge m] at j; exact Nat.lt_of_add_lt_add_right j
  rcases m.eq_or_lt with rfl|m
  · rw [OmegaY.PTO.old_cut g.align.cu] at l ⊢
    rw [p.sb _ l,p.head]
    exact a.gap l g.align.uw
  rw [(g.copy S z).B z le_rfl,R5TriMarks.head S k M m.le w]
  rcases lt_or_ge x u with v|v
  · rw [p.sb _ v]
    have h := a.gap v g.align.uw
    have q := g.across w m
    exact ⟨h.1.trans q.1,h.2.trans q.2⟩
  obtain ⟨r,n,rfl⟩ := g.align.tail_pos v
  rw [(g.copy S r).sb _ le_rfl,(R5TriMarks.star S k M n).2]
  exact g.gap ((old_strict c u).lt_iff_lt.mp l) w m

theorem layout (a : Layout K F (out k) M)
    (high : ∀ ⦃y s t⦄, c ≤ y → y < F.width → In F y s → S.child y s t →
      k.P ≤ M.A y s → Leaf H (out k) L y t)
    (boundary : ∀ ⦃y⦄, c ≤ y → y < F.width → Boundary K H (out k) L y)
    (star : ∀ ⦃y⦄, c ≤ y → y+1 < F.width → Star H (out k) L y) :
    Layout K D (out k) N := by
  have p := g.fixed S
  have u₀ := g.align.uw
  refine ⟨a.path,g.align.sound,a.width.trans_le (Nat.le_add_right _ _),?_,?_,?_,
    fun _ _ l w => g.join_gap S a l w⟩
  · intro y t w i
    rcases lt_or_ge y u with l|l
    · exact (p.left l).leaf g.align.orig.toOrdered (a.leaf (l.trans u₀) ((Align.left_in l).mp i))
        (fun z e => ⟨z,rfl,(Align.splice_left_max l).mp e⟩) (Align.splice_left_none l).mp
    by_cases h : y = u ∧ t < b
    · obtain ⟨rfl,h⟩ := h
      have q := (Fixed.low_mem g.align h.le).mp i
      exact p.low_leaf g.align h q (a.leaf u₀ q)
    obtain ⟨z,m,rfl⟩ := g.align.tail_pos l
    have j : z < F.width := by rw [old_ge m] at w; exact Nat.lt_of_add_lt_add_right w
    obtain ⟨s,e,q⟩ := S.cover ((g.align.right_in _).mp i)
    have cut : z = c → b ≤ t := by
      rintro rfl
      exact le_of_not_gt fun v => h ⟨OmegaY.PTO.old_cut g.align.cu,v⟩
    apply right_leaf g.align m cut
    rw [g.pull_eq S]
    apply high m j e q
    rcases m.eq_or_lt with rfl|m
    · exact le_of_not_gt fun v => (cut rfl).not_gt (S.strict q
        (S.retained (g.align.orig.shape g.align.edge).2.2.1) ((g.before_iff e).mp v))
    exact ((g.after m j).trans (g.table.head j (.inl e))).le
  · intro y w
    rcases lt_or_ge y u with l|l
    · exact (p.left l).boundary (a.boundary (l.trans u₀))
    obtain ⟨z,m,rfl⟩ := g.align.tail_pos l
    rw [old_ge m] at w
    exact (g.copy S z).boundary (boundary m (Nat.lt_of_add_lt_add_right w))
  intro y w
  rcases lt_or_ge y u with l|l
  · exact (p.left l).star (a.star (by omega))
  obtain ⟨z,m,rfl⟩ := g.align.tail_pos l
  rw [old_ge m] at w
  change z + (u-c) + 1 < F.width + (u-c) at w
  exact (g.copy S z).star (star m (by omega))

theorem finish (a : Layout K F X M) (t : Tails F X M (m+1) v) (pos : 1 ≤ m)
    (pre : X.dropLast <+: k.X.dropLast) (path : IBLP.Path X k.X)
    (z : Layout K D (out k) N) :
    IBLP.Path X (trim k (v m)) ∧ R (trim k (v m)) < R X ∧ Work K D (trim k (v m)) m := by
  have u₀ := g.align.uw
  have c₀ := g.align.cu
  have w : F.width-1 < F.width := by omega
  have l : c ≤ F.width-1 := by omega
  have e : (D).width-1 = f (F.width-1) := by
    rw [old_ge l]; change F.width+(u-c)-1 = _; omega
  refine t.finish pos g.stage pre ?_ ?_ ?_ a.path path z
  · rw [g.pivot]; exact a.tailHigh g.align.old (.inl (g.align.orig.shape g.align.edge).2.2.1)
  · rw [e,(g.copy S _).B _ le_rfl,(g.copy S c).lim]
    exact (R5TriMarks.boundary S k M l w).2.2
  rw [e,(g.copy S _).sa _ le_rfl]
  exact (R5TriMarks.star S k M l).1

end Vertical
end
end R5TriSplice
