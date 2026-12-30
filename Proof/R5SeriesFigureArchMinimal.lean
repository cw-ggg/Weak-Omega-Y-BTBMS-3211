import R5SeriesFigureArchEndpoint

/-! 在正指标中向下取首次覆盖目标的闭段。实际极限列总可继续下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open R5PointAnchor (Live increasing smaller rank_last)
open Wave (Real)
variable {t0 : Data}

theorem smaller_live (k : Link K v z y x u b w t) (a0 : Real K t0) (u0 : t0.2 < t.val.val)
    (g : Live (code b)) : ∃ u' b', R b' < R b ∧ Holds K (raw v z) (raw u' b') ∧
      t0.2 < (roof (raw v z) (raw u' b')).2 := by
  obtain ⟨c,e⟩ := Cycle.ordinary a0
  rw [e] at u0 ⊢
  have f : Live (code t) := by rw [k.out];exact Socket.out_live g
  obtain ⟨n,h⟩ := R5PointAnchor.cofinal ((Nest.rank_lt _ _).mpr u0)
  have h' := h.trans_lt (increasing f (Nat.lt_succ_self n))
  have l : R (child b (n+1)) < R b := smaller g.ne _
  have p0 : 0 < R (child b (n+1)) := zero_le.trans_lt (increasing g (Nat.succ_pos n))
  obtain ⟨u1,d0,_⟩ := represent p0 (l.trans ((Nest.rank_lt _ _).mpr k.cap.2))
  obtain ⟨w1,t1,q0⟩ := k.down d0 l.le
  have t1eq : t1 = child t (n+1) := R5PointAnchor.code_inj (q0.out.trans
    (Socket.step (by rw [k.position];omega) g k.out _).symm)
  exact ⟨_,_,l,⟨_,_,_,_,_,_,_,_,rfl,rfl,q0⟩,by rw [q0.eq,t1eq];exact (Nest.rank_lt _ _).mp h'⟩

theorem previous {b0 : Cut} (k : Short K (raw u b)) (e : R b = Order.succ (R b0))
    (h : raw u b ≠ unit K) : ∃ u0, Short K (raw u0 b0) ∧ raw u b = bump (raw u0 b0) := by
  have l := (Order.lt_succ _).trans_eq e.symm
  have g : 0 < R b0 := by
    apply lt_of_le_of_ne zero_le;intro n
    obtain ⟨c,d0,f⟩ := unit_value K
    have r0 : b = c := Anchor.eq_rank (e.trans (by rw [← n,Order.succ_eq_add_one,zero_add,f]))
    have q0 : (raw u b).2 = (unit K).2 := by rw [d0,r0];rfl
    exact h (Prod.ext ((k.1.equal (short_unit _).1).mpr q0) q0)
  obtain ⟨u0,d0,_⟩ := represent g (l.trans ((Nest.rank_lt _ _).mpr k.2))
  obtain ⟨_,_,e0,v0⟩ := Zero.real d0.bump
  have b1 := Anchor.eq_rank (e.trans (Zero.bump_rank e0).symm)
  refine ⟨_,d0,?_⟩;rw [e0]
  exact Prod.ext ((k.1.equal v0.1).mpr (by rw [b1];rfl)) (by rw [b1];rfl)

theorem minimal (g : Holds K s q) (a0 : Real K t0) (l : (Wave.peak s).2 ≤ t0.2)
    (h : t0.2 < (roof s q).2) : ∃ c, Short K c ∧ c.2 < q.2 ∧
      (roof s c).2 ≤ t0.2 ∧ t0.2 < (roof s (bump c)).2 := by
  obtain ⟨u,b,rfl,_⟩ := Zero.real g.cap
  induction b using R5WEqualityWindow.orderF.wf.induction generalizing u with
  | h b ih =>
    have ne : raw u b ≠ unit K := by intro e;rw [e,roof_unit] at h;exact h.not_ge l
    rcases R5PointAnchor.split_word (code b) with d|⟨_,d⟩|d
    · exact (g.cap.1.info.1.ne' (R5PointAnchor.rank_nil d)).elim
    · have w0 := rank_last d
      have p0 := (Order.lt_succ _).trans_eq w0.symm
      have p1 := (Nest.rank_lt _ _).mp p0
      obtain ⟨u0,m,e⟩ := previous g.cap w0 ne
      rcases le_or_gt (roof s (raw u0 (child b 0))).2 t0.2 with v0|v0
      · exact ⟨_,m,p1,v0,by rw [← e];exact h⟩
      obtain ⟨_,k,i0,j0⟩ := ih _ ((R5TriProbe.compare _ _).mp p0) _ m (g.down m p1.le) v0
      exact ⟨_,k,i0.trans p1,j0⟩
    obtain ⟨v,z,y,x,u1,b1,w,t,rfl,e0,k⟩ := g
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj e0
    rw [k.eq] at h
    obtain ⟨_,_,k0,f0,l0⟩ := smaller_live k a0 h d
    obtain ⟨_,m,m0,q0⟩ := ih _ ((R5TriProbe.compare _ _).mp k0) _ f0.cap f0 l0
    exact ⟨_,m,m0.trans ((Nest.rank_lt _ _).mp k0),q0⟩

end
end R5Series.Figure.Gate.Arch
