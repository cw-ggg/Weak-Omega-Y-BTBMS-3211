import R5ZFeeActiveNeeded
/-! 原词全局回读只查后副列紧后格。在此局部条件下，非公用父条件也是必要的。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}

def LaterFirst (A : Table) := ∀ ⦃f m h u v⦄, Copy A f m h u v → f+1 < u → u+1 < v →
  records A (u+1) < signal u m

theorem LaterFirst.at_site (c : LaterFirst A) (s : Anchors A) (o : A.Ordered)
    (p : Site A m u v) : Place A m u v := by
  obtain ⟨f,h,y⟩ := p
  have r := y.range o
  have m0 := y.source.direct.1.left.trans (y.first o)
  refine ⟨by rw [r.starts];exact r,(s.positive o y.source.last.paid.1 y.source.positive).2,m0,
    fun ⦃_⦄ l b => body_ground y.source r l b,?_⟩
  intro x i g l b a w t
  have z : u+1 < v := by omega
  obtain ⟨_,d⟩ := (r.span _).mpr ⟨l,b⟩
  have v0 := ((mirror_iff y.source).mp r.starts).choose_spec.1
  have e := Table.lower d (Table.dest v0.lowChild.bit) (ground_le (Table.valid d))
  refine silent_inside o e m0 ?_ a w t
  rcases (show f+1 ≤ u from y.first o).eq_or_lt with rfl|k
  · exact later_signal o y.strict y.source r z (fun h => (lt_irrefl _ h).elim)
  exact c y k z

theorem actual_iff (c : LaterFirst A) (s : Anchors A) (o : A.Ordered) :
    Actual A original ↔ Inactive A := by
  constructor
  · intro a m u v i p _ r b k h T w l
    have y := c.at_site s o p
    obtain ⟨_,e,t⟩ := y.first b r
    rw [w] at e
    rw [← (List.cons.inj e).2] at t
    have h0 : k < m := (t _ List.mem_cons_self).1
    exact ((recorded o a p r b w l.le).resolve_right h0.ne).resolve_left l.ne'
  intro e m u v i h r l
  have y := c.at_site s o h
  have p : Marked A m u v := ⟨y,fun ⦃_⦄ d f =>
    y.mark_of f d s o (or_iff_not_imp_left.mpr fun n => e h n d f)⟩
  have a : Anchored original := fun _ => rfl
  refine ⟨p.low o r l,?_⟩
  cases k : absName A m v i with
  | none =>
    have n : rel A m v i = none := by
      unfold absName at k
      rw [← expand_body,Option.map_eq_none_iff] at k
      exact k
    have t : (original.fill A m u v i).tail = weak A u i v := by rw [Atlas.fill,fill];simp only [n];rfl
    have z := (p.thin o r l k).thick s o le_rfl (p.base.trans p.before.le) 0
    rw [Nat.add_zero,run_zero] at z
    exact ⟨t,by rw [t];exact z⟩
  | some n =>
    obtain ⟨j,b,w⟩ := find_root o p.block r.1.left l
    obtain ⟨z,H,D,h0,d0,r0⟩ := (p.stem r w b k).inner o a
    exact ⟨j,b,w,z,H,D,h0,d0,congrArg (fun y => (ofLex y).1) r0,congrArg (fun y => (ofLex y).2) r0⟩

open OmegaY.Expansion.Dynamics (Expr)

theorem actual_local {word : Expr} (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (fee : secondRow < g) (head : word.val.take 3 = [1,2,4]) (use : publicAt (code word) q)
    (c : LaterFirst (code word)) :
    Actual (code word) original ∧ Result word q d j g ↔ Inactive (code word) := by
  rw [and_iff_left (actual_fees first top fee head use),actual_iff c (relative head) (code_order _)]
end
end R5Z.Fee.Pieces.Forest.Active
