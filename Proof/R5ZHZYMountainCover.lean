import R5ZHZYMountainKey
import Rank
import OneY.Dynamics
/-! 宽度、动态与静态支付在真实孩子上同步保持。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZHZYMountain
open OneY OneY.Numeric OneY.Normalization
open R5WReselectReview (Cut)
open R5PointAnchor (code gen)
open R5TriProbe (R)

structure Cover (m : ℕ) (s : ZeroY.Expr) (B : Cut) : Prop where
  pos : 0 < m
  shape : Shape (code B)
  size : (code B).columns.length = length s
  pay : ∀ {i r v p}, v < length s → Edge s i r v p →
    i ≤ m ∧ Path (code B) (need s m i r v) v p

variable {m i r v p n : ℕ} {s : ZeroY.Expr} {B : Cut} {z : RootAddress}

theorem Cover.anc (h : Cover m s B) (w : v < length s)
    (a : ((graph s i).row r).Ancestor p v) :
    i ≤ m ∧ Path (code B) (need s m i r v) v p := by
  induction a with
  | direct hp => exact h.pay w hp
  | step _ hp ih =>
    have q := ih (((graph s i).row r).parent_left hp |>.trans w)
    have t := h.pay (i:=i) (r:=r) w hp
    refine ⟨t.1,t.2.trans ?_⟩
    unfold need root
    rw [(graph s i).rootAt_of_parent hp]
    exact q.2

theorem Cover.pop (h : Cover m s B) (l : 0 < length s) :
    ∃ D : Cut, R D < R B ∧ Cover m (s.take (last s)) D := by
  have w : length s = last s+1 := by unfold last;omega
  obtain ⟨D,lt,g,sz,save⟩ := trim h.shape (h.size.trans w)
  have len := length_take s (last s) (by omega)
  refine ⟨D,lt,h.pos,g,sz.trans len.symm,?_⟩
  intro i r v p bound a
  rw [len] at bound
  have t := agree_take s (last s)
  have old : Edge s i r v p := (t i r _ bound).symm.trans a
  have y := h.pay (by omega) old
  unfold need root
  rw [t.root bound]
  exact ⟨y.1,save _ _ _ bound y.2⟩

theorem Cover.copy (cut : CutLaw) (h : Cover m s B) (hz : Bad s z) (pos : 0 < n) :
    ∃ D : Cut, R D < R B ∧ Cover m (expand s n) D := by
  have l : last s < length s := by unfold last; have := hz.nonempty; omega
  have w : length s = last s+1 := by unfold last; have := hz.nonempty; omega
  obtain ⟨bound,pay⟩ := h.pay l (control hz)
  obtain ⟨F,down,g,sz,same,seam⟩ := cut (gen B) h.shape (h.size.trans w) hz.left
    (allowed h.pos (control hz)) pay pos
  obtain ⟨D,eq,lt⟩ := descent down
  refine ⟨D,lt,h.pos,eq.symm ▸ g,by rw [eq,hz.width]; exact sz,?_⟩
  intro i r j p hj new
  obtain ⟨v,b,u,q,src,old,keep,mj,mp,limit⟩ := trace hz hj new
  have vl : v < length s := by rcases src with t|t <;> omega
  obtain ⟨lev,pd⟩ := h.pay vl old
  refine ⟨lev,?_⟩
  have image : Path F (rename (last s) z.column b (need s m i u v)) j p := by
    rw [mj,mp]
    rcases src with ⟨vx,bn⟩|⟨rfl,bn,lo⟩
    · exact same b bn v vx _ q pd
    exact seam b bn _ (allowed h.pos old) (cheaper hz bound lo) q pd
  rw [eq]
  unfold need at image
  rw [key_shift] at image
  exact weaken image (key_le limit (fun _ => keep (by omega)) lev)
theorem Cover.step (cut : CutLaw) (h : Cover m s B) {t : ZeroY.Expr} (a : Step t s) :
    ∃ D : Cut, R D < R B ∧ Cover m t D := by
  obtain ⟨ne,n,rfl⟩ := step_iff_nonempty.mp a
  have g := h.pop (List.length_pos_iff.mpr ne)
  cases n with
  | zero =>
    rw [show expand s 0 = s.take (last s) from ZeroY.Expr.ext (expandValues_zero _ _)]
    exact g
  | succ n =>
    cases hz : findBadRoot s.values s.legal (last s) with
    | none =>
      rw [show expand s (n+1) = s.take (last s) from ZeroY.Expr.ext
        (expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp hz))]
      exact g
    | some z => exact h.copy cut hz (Nat.succ_pos _)

theorem Cover.bound (cut : CutLaw) (h : Cover m s B) : rank s ≤ R B := by
  induction s using wf.induction generalizing B with
  | h s ih =>
    apply rank_le_of_children
    intro t a
    obtain ⟨D,lt,g⟩ := h.step cut a
    exact (ih t a g).trans_lt lt
end R5ZHZYMountain
