import R5ZFeeForestOffsets
/-! 由较小单树、普通尾和短返回同时取得原表的全部低片条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k w z : ℕ} {g h H : Addr} {a b : Side}
  {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν]
  {P : Parts γ β ν}

variable (c : Input A q d P) (s : Anchors A) (o : A.Ordered)
include c s o

theorem Input.back {f' m' : ℕ} {h' : Addr} (p : Issuer A f m h) (t : after A f < limit f m h)
    (p' : Issuer A f' m' h') (t' : after A f' < limit f' m' h')
    (l : m ≤ r) (k : r ≤ f) (e : f' = f+n) (z : m' = push r n m) :
    PieceCheck (mirrors A f' m' h') ((mirrors A f m h).map (moveWord r n))
      (portions A (fill A P) f' m' h') (portions A (fill A P) f m h) := by
  rw [← words_zero A f' m' h' 2]
  apply c.match (q:=2) (d:=0) (q':=r) (d':=n) s o p' t' p t (by omega)
  intro u v x y a b t
  rw [Nat.add_zero] at t
  subst u m'
  exact .back b.site a.site l (k.trans (b.first o).le)

theorem Input.siblings : SiblingRead A (fill A P) := by
  intro f m n h p _ t e v w
  exact c.back s o p v (p.transfer e t) w p.direct.1.left.le le_rfl rfl (push_left p.direct.1.left).symm

structure Short (A : Table) (q L j : ℕ) : Prop where
  direct : ∀ ⦃r m H g⦄, LastPaid A r m H → 0 < H.deg → Band A H r g → Continued A (r+1) g →
    A.Return r (r+1) → LastPaid A (r+1) m H → Pending q L j r 1 (r+1) → ¬ A.Over r 1 (r+1)
  low : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → Pending q L j r d (r+1) → ¬ A.Over r d (r+1)
  same : ∀ ⦃r m H g d⦄, LastPaid A r m H → 0 < H.deg → Band A H r g →
    link A r H = some (r+d) → LastPaid A (r+1) r g → 0 < g.deg → Quiet A r r ground (initial H r) →
    A.Return r (r+d) → LastPaid A (r+d) m H → LastPaid A (r+d+1) (r+d) (g.map (push r d)) →
    ∀ i, i ≤ r+1+lowSpan A (r+d) H → Pending q L j r d i → ¬ A.Over r d i
  twins : ∀ ⦃f m d h⦄, Issuer A f m h → 0 < d → Direct A m (f+d) →
    col A f = col A (f+d) → after A f < limit f m h →
    ∀ i, i ≤ f + spanLength A (f+d) m h → Pending q L j f d i → ¬ A.Over f d i

theorem Input.review (q0 : 2 ≤ q) (u : Short A q d j) : BodyReview A q d j (fill A P) := by
  refine ⟨c.sorted s o,c.siblings s o,u.direct,u.low,?_,u.twins,?_⟩
  · intro r m H g n p l b k e t w z a y
    refine ⟨u.same p l b k e t w z a y,fun w' => ?_⟩
    have b' := return_band p b a y
    have t' : 0 < (g.map (push r n)).deg := by rw [Addr.deg_map];exact t
    rw [← mirrored_sections p b t w,← mirrored_sections a b' t' w']
    exact c.back s o ⟨(b.source p e t).2.1,e,t⟩ ((direct_test p b t).mp w)
      ⟨(b'.source a y t').2.1,y,t'⟩ ((direct_test a b' t').mp w') le_rfl (Nat.le_succ r)
      (by omega) (push_at r n).symm
  intro r m H g p _ _ t b b' e e' _ _ a a'
  have t' : 0 < (g.map (push q d)).deg := by rw [Addr.deg_map];exact t
  have v := self_quiet p.fromQ a
  have v' := self_quiet (Nat.add_le_add_right p.fromQ d) a'
  rw [← mirrored_sections p.left b t v,← mirrored_sections p.right b' t' v',
    ← words_zero A (r+d+1) (r+d) (g.map (push q d)) 2]
  apply c.match (q:=q) (d:=d) (q':=2) (d':=0) s o
    ⟨(b.source p.left e t).2.1,e,t⟩ ((direct_test p.left b t).mp v)
    ⟨(b'.source p.right e' t').2.1,e',t'⟩ ((direct_test p.right b' t').mp v') (by omega)
  intro x y i j l h f
  rw [Nat.add_zero] at f
  subst i
  exact .forth l.site h.site q0 p.fromQ
end
end R5Z.Fee.Pieces.Forest
