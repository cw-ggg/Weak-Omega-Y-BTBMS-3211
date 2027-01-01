import R5ZFeeStarDegree
/-! 最大返回把所有额外组分为已越过的旧组及至多一组当前自由位。
    两份试片的所有直接孩子严格越过落点的旧要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Failure.FeeStar
open OmegaY.Normalization.Scale Table OY
open OneY.Normalization (push)
variable {A B C : Table} {x q d j i t : ℕ} {g h P G H : Addr} {a b : Row}
local notation "μ" => push q d

structure Window (A B : Table) (q d : ℕ) (h : Addr) : Prop where
  ord : B.Ordered
  last : LastReturn B q (q+d)
  top : SlotMax B (q+d) q h
  same : A.Same B (q+d)
  raised : ∃ H, A.Peak (q+d) H q ∧ h < H
  slide : A.Slide B q d (q+d+1)

theorem window_of_first (w : First C q d j) (o : C.Ordered) (s : SlotMax C (q+d) q h)
    {p : A.Peak (q+d) H q} (v : Virtual p B) (t : C.Same p.down (q+d+1)) (ob : B.Ordered) :
    Window A B q d h := by
  have e := t.trans v.start.symm
  have r := w.last o
  have l := r.earlier
  refine ⟨ob,⟨l,?_,?_⟩,⟨(e (Nat.lt_succ_self _)).mp s.bit,fun ⦃_⦄ y => s.high ((e (Nat.lt_succ_self _)).mpr y)⟩,
    p.down_same.symm.trans (v.start.symm.restrict (Nat.le_succ _)),
    ⟨H,p,((Raised.address p t).mp s.bit).2⟩,?_⟩
  · intro k i y
    exact (e (Nat.lt_succ_self _)).symm.trans ((r.eq y).trans (e (Nat.lt_succ_of_lt l)))
  · intro i u y f
    exact r.last u y (fun ⦃_ _⦄ k => (e (Nat.lt_succ_self _)).trans
      ((f k).trans (e (Nat.lt_succ_of_lt y)).symm))
  · simpa only [Nat.add_sub_cancel_left] using v.packed

namespace Window
variable (w : Window A B q d h)
include w

theorem anchored : A.Anchor B q d := by
  have l := w.last.earlier
  exact Anchor.basic w.ord (w.same.restrict l) (fun ⦃_ _⦄ y => (w.same l).trans (w.last.eq y).symm)

theorem over (r : Direct A q i) (y : i ≤ q+d) : ∃ g, A g q i ∧ h < g := by
  rcases y.eq_or_lt with rfl|l
  · obtain ⟨H,p,k⟩ := w.raised
    exact ⟨_,p.bit,k⟩
  obtain ⟨k,g,t,_,v,z⟩ := w.last.diff w.ord r.1.left l
  have b := (w.same l).mpr v
  obtain rfl := le_antisymm (r.2 ⟨g,b⟩) t
  exact ⟨g,b,lt_of_not_ge fun e => z (Table.lower w.top.bit (Table.loc v) e)⟩

theorem over_image (r : Direct B (q+d) (i+d)) (y : i ≤ q+d) :
    ∃ g, B g (q+d) (i+d) ∧ h.map (μ) < g := by
  have v : q < i := by have := r.1.left;omega
  have k := Nat.lt_succ_of_le y
  have a : Direct A q i := by
    refine ⟨(below_shift w.slide v k).mp r.1,?_⟩
    rintro j ⟨b,m⟩
    have s := w.slide.carry k m
    rw [push_right v.le] at s
    exact (pushMono q d).le_iff_le.mp ((r.2 ⟨_,s⟩).trans_eq (push_at _ _).symm)
  obtain ⟨g,m,e⟩ := w.over a y
  have u := w.slide.carry k m
  rw [push_right v.le,push_at] at u
  exact ⟨_,u,shiftMono q d e⟩

theorem divide (r : GroupAt A B x q d a b P G) :
    (P ≠ .sky ∧ P ≤ h) ∨ ∃ t, h = P.tip q t := by
  have v := r.loc
  rw [r.low] at v
  have u := (w.same.loc w.last.earlier).mp v
  have f := w.top.high (w.last.bound w.ord u r.start r.gap r.bounds.lower)
  rcases le_or_gt P h with z|z
  · exact .inl ⟨fun e => (Addr.lt_sky (Table.pos w.top.bit)).not_ge (e ▸ z),z⟩
  right
  rcases (Table.loc w.top.bit).atCol with y|⟨R,t,e,_⟩
  · have k : h.size ≤ q := (Addr.size_eq (Table.pos y)).trans_le (Table.lt y)
    exact ((Addr.lt_tip (Table.valid y) k z 0).not_ge f).elim
  rw [e] at f z ⊢
  have k := (Table.valid w.top.bit)
  rw [e] at k
  have t' := Addr.base_mono k.1 k.2.1 f
  have m := le_antisymm t' (le_of_not_gt fun b => (Addr.lt_tip u.valid.1 u.valid.2.1 b t).not_ge z.le)
  exact ⟨t,by rw [m]⟩

theorem current (r : GroupAt A B x q d a b P G) (e : h = P.tip q t) : G.deg ≤ t := by
  rcases eq_or_ne P .sky with u|u
  · have v : Loc B q (P.tip q (t+1)) := by rw [u];exact Loc.head _ _ _
    exact r.bounds.band t (w.last.gap w.ord v
      (fun y => (Addr.tip_right P q (Nat.lt_succ_self t)).not_ge ((w.top.high y).trans_eq e))
      r.start r.gap)
  rcases lt_or_ge (t+1) P.deg with l|l
  · have v := Table.loc w.top.bit
    rw [e] at v
    exact r.bounds.band t (w.last.gap w.ord
      (Loc.after (v.prefix.resolve_left u) ((Addr.permits_iff u).mpr l))
      (fun y => (Addr.tip_right P q (Nat.lt_succ_self t)).not_ge ((w.top.high y).trans_eq e))
      r.start r.gap)
  exact Nat.le_of_lt_succ ((r.bounds.degree u).trans_le l)

/-- 该低位实际由哪一棵直接孩子供应，以及它在 z 真正达到的高度。 -/
theorem supply (r : GroupAt A B x q d a b P G) (l : x ≤ q+d) :
    ∃ i g, Direct B (q+d) (i+d) ∧ Inside B (i+d) (x+d) ∧ B g (q+d) (i+d) ∧ h.map (μ) < g := by
  have y := (mem_rows.mp r.src).1
  have k := (Table.loc y).root
  rw [r.low,Addr.q_tip] at k
  have s : A b.1 q x := by
    rcases k.eq_or_lt with e|e
    · rwa [e]
    apply (Table.branch y e le_rfl).mpr
    rw [r.low] at y ⊢
    exact (Table.loc y).source e
  have f := w.slide.carry (Nat.lt_succ_of_le l) s
  rw [push_at,push_right (Table.lt s).le] at f
  obtain ⟨j,⟨v,b',_⟩,_⟩ := issuer f
  have z := v.1.left
  have u : j ≤ x+d := b'.elim (fun e => e.le) (fun e => e.left.le)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
  obtain ⟨g,c,m⟩ := w.over_image v (by omega)
  exact ⟨i,g,v,b',c,m⟩
end Window
end R5Z.Failure.FeeStar
