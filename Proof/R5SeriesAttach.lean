import R5SeriesGateCopy
import R5SeriesOutletCopy

/-! 公共双层点后，后段可以由任意等秩的标准式替换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (child code Live Ready rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {a b x y : Cut} {r : ℕ}

structure EqualFixed (A : Table) (y : Cut) : Prop where
  eq : wt 2 A = R y
  fixed : ω ^ R y = R y
  ready : Ready (code y).columns

theorem fixed_sup {f : ℕ → Ordinal.{0}} (h : ∀ n, ω ^ f n = f n) :
    ω ^ (⨆ n, f n) = ⨆ n, f n := by
  rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact congrArg iSup (funext h)

theorem live_w (z : Gate A r) (e : wt (r+1) A = R x) (v : Live (code x)) :
    ∃ j h a, A.n = j+1 ∧ A.Peak j h a ∧ r+1 ≤ a := by
  have pos : 0 < R x := zero_le.trans_lt (smaller v.ne 0)
  have m : r+1 < A.n := lt_of_not_ge fun l => pos.not_ge (e.ge.trans_eq (wt_empty l))
  obtain ⟨j,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
  rcases active_or A (r+1) j with f|⟨g,i,l,u⟩
  · rw [wt_blank w (by omega) f,rank_limit v] at e
    have h : wt (r+1) (A.take j) < ⨆ n, R (child x n) := by rw [← e];exact Order.lt_succ _
    obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp h
    exact (Order.succ_le_iff.mpr t |>.not_gt ((smaller v.ne _).trans_eq
      ((rank_limit v).trans e.symm))).elim
  obtain ⟨t,a,h⟩ := (split_last A j).resolve_left (fun b => b u)
  exact ⟨j,t,a,w,h,z.crossTail.active h l u⟩

theorem lowerAt {o : Ordinal.{0}} (t : o < R x) : ∃ b : Cut, R b = o := by
  letI := R5WEqualityWindow.orderF
  rw [R5TriProbe.position] at t
  obtain ⟨b,rfl⟩ := typein_surj R5WReselectReview.below
    (t.trans (typein_lt_type R5WReselectReview.below x))
  exact ⟨_,R5TriProbe.position b⟩

def Rule (A : Table) := ∀ {r : ℕ} {a x y : Cut}, Gate A r → EqualFixed (A.take r) a →
    wt (r+1) A = R x → code y = Outlet.attach (code a) (code x) → EqualFixed A y

theorem substitution (A : Table) : Rule A := by
  induction A using (InvImage.wf (wt 2) Ordinal.lt_wf).induction with
  | h A ih =>
    intro r a x y v g e f
    have ready := Outlet.ready g.ready f
    have r0 := v.cut
    have ih' {B : Table} (p : wt 2 B < wt 2 A) : Rule B := ih B p
    rcases R5PointAnchor.split_word (code x) with z|⟨s,z⟩|z
    · have w : A.n = r+1 := by
        apply le_antisymm _ v.wide
        exact le_of_not_gt fun t => (wt_pos t).not_ge (e.le.trans_eq (R5PointAnchor.rank_nil z))
      rw [z] at f
      have a' : R y = OneY.PairPTO.epsilonAbove (R a) :=
        R5PointAnchor.double_rank (x:=a) f g.ready g.fixed
      refine ⟨?_,?_,ready⟩
      · have p := g.fixed
        rw [← g.eq] at p
        rw [v.finish w p,a',g.eq]
      rw [a'];exact OneY.PairPTO.epsilonAbove_fixed _
    · rw [R5PointAnchor.rank_last z] at e
      obtain ⟨j,w,m,p⟩ := v.successor e
      have u (n : ℕ) : EqualFixed (term p n) (child y n) := by
        induction n with
        | zero =>
          have h : Rule (term p 0) := ih' (lt_wt (term_step p w r0.le 0))
          rw [term_zero] at h
          have t : (A.take j).take r = A.take r := take_take _ p.left.le
          rw [term_zero]
          exact h (v.short p.left) (t ▸ g) m (Outlet.empty_base f z)
        | succ n sub =>
          obtain ⟨b,l⟩ := v.copies_more p n
          have prev : EqualFixed ((term p (n+1)).take (border j r n)) (child y n) := by
            rw [term_head];exact sub
          exact ih' (lt_wt (term_step p w r0.le (n+1))) b prev (l.trans m) (Outlet.empty_more f z n)
      refine ⟨?_,?_,ready⟩
      · rw [wt_limit p w r0.le,rank_limit (Outlet.empty_live f z)]
        exact congrArg iSup (funext fun n => (u n).eq)
      rw [rank_limit (Outlet.empty_live f z)];exact fixed_sup (fun n => (u n).fixed)
    · have u (n : ℕ) : R (child y n) < wt 2 A ∧ ω ^ R (child y n) = R (child y n) := by
        have c := (smaller z.ne n).trans_eq e.symm
        obtain ⟨B,l,p,m,_,b⟩ := v.reach c.le
        have r := ih' (b c) l (p ▸ g) m (Outlet.step z f n)
        exact ⟨r.eq.ge.trans_lt (b c),r.fixed⟩
      refine ⟨le_antisymm ?_ ?_,?_,ready⟩
      · obtain ⟨j,h,s,w,p,l⟩ := live_w v e z
        rw [wt_limit p w (by omega)]
        apply Ordinal.iSup_le
        intro n
        have c := lt_wt (term_step p w l n)
        obtain ⟨t,b⟩ := lowerAt (c.trans_eq e)
        obtain ⟨q,i,d⟩ := Outlet.realized z f (b.trans_lt (c.trans_eq e))
        have g0 : EqualFixed ((term p n).take r) a := by
          rw [term_cut _ _ (by have := p.left;omega)];exact g
        exact (ih' (lt_wt (term_step p w (by omega) n)) (v.advance p l n) g0 b.symm d).eq.le.trans i.le
      · rw [rank_limit (Outlet.live z f)];exact Ordinal.iSup_le fun n => (u n).1.le
      rw [rank_limit (Outlet.live z f)];exact fixed_sup fun n => (u n).2

end
end R5Series
