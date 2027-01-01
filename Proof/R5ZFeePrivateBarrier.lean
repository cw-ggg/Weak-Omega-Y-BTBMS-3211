import R5ZFeeCopyReturn
/-! 同组副列及其后裔的界。退出后再次取到组内正次须先超过镜像。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {q d x i u v m f y : ℕ} {g h : Addr}

theorem silent_inside (o : A.Ordered) (p : A ground u x) (l : m < u)
    (r : records A (u+1) < signal u m) (w : m ≤ i) (b : i ≤ u) (a : A g i x) : g ≤ ground := by
  have z := at_next o p
  have t := Table.lt p
  rcases (show u+1 ≤ x from t).eq_or_lt with e|e
  · subst x;exact signal_open z l r w a
  apply signal_open z l r w
  by_contra n
  obtain ⟨j,h,c,d,v,k⟩ := o e (Nat.lt_succ_iff.mpr b) a n
  have h0 := signal_open z l r (w.trans c.le) v
  rcases (Nat.lt_succ_iff.mp d).eq_or_lt with rfl|t
  · exact k (Table.lower p (Table.loc v) h0)
  exact k ((Table.branch p t h0).mpr ((Table.branch z t h0).mp v))

theorem copy_silent (o : A.Ordered) (k : Local A q) (l : q ≤ f) (p : Issuer A f m h)
    (t : after A f < limit f m h) (r : records A u = mirror f m h) (z : A.BelowCol u x)
    (w : m ≤ i) (b : i ≤ u) (a : A g i x) : g ≤ ground := by
  obtain ⟨_,v⟩ := z
  have r0 := ((mirror_iff p).mp r).choose_spec.1
  have y := Table.lower v (Table.dest r0.lowChild.bit) (ground_le (Table.valid v))
  exact silent_inside o y (p.direct.1.left.trans r0.direct.1.left)
    (copy_signal o k l p t r ((show u+1 ≤ x from Table.lt v).trans_lt (Table.bound v))) w b a

theorem before_mirror (u : records A x < mirror f m h) (v : A g i x) :
    i ≤ f ∧ (i = f → g ≤ ground) := by
  obtain ⟨a,t,l⟩ := record_above v
  have s := Outer.sorted A x
  cases c : records A x with
  | nil => rw [c] at t;contradiction
  | cons z L =>
    rw [c] at t u s
    have d := (List.mem_cons.mp t).elim Eq.le (fun b => ((List.pairwise_cons.mp s).1 _ b).le)
    have j : entry i g ≤ entry f ground := l.trans (d.trans ((consLe.mp u.le).elim le_of_lt (fun v => v.1.le)))
    rcases Prod.Lex.le_iff.mp j with b|⟨e,b⟩
    · exact ⟨b.le,fun l => (b.ne l).elim⟩
    exact ⟨e.le,fun _ => b⟩

theorem before_bound (p : Issuer A f m h) (a : A ground f x) (t : records A x < mirror f m h) :
    ¬ A (raisedOne m h) m x := by
  have z := raised_spec p.last.paid.1 p.positive
  have b : ground < raisedOne m h := (ground_le (Table.valid (owner_low p.last.paid.1 p.positive).1)).trans_lt z.2.2.1
  intro n
  have d : Direct A f x := ⟨⟨_,a⟩,fun ⦃_⦄ w => (before_mirror t w.choose_spec).1⟩
  have l : SlotMax A x f ground := ⟨a,fun ⦃_⦄ w => (before_mirror t w).2 rfl⟩
  have first : entry f ground ∈ records A x := (has _).mpr ⟨a,fun ⦃_⦄ v => l.high v,
    fun ⦃_ _⦄ i t => (i.not_ge (d.2 ⟨_,t⟩)).elim⟩
  obtain ⟨c,u,e,v⟩ := cell_above n
  have k : entry m (raisedOne m h) ≤ c := Prod.Lex.le_iff.mpr (e.lt_or_eq.imp_right (fun y => ⟨y,v⟩))
  have y : c ≠ entry f ground := by intro w;rw [w] at v;exact b.not_ge v
  have s := Outer.sorted A x
  cases r : records A x with
  | nil => rw [r] at first;contradiction
  | cons j V =>
    rw [r] at t first u s
    obtain ⟨q,w⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp first with rfl|a0
    · have u0 := (List.mem_cons.mp u).resolve_left y
      have r0 := ((List.cons_lt_cons_iff.mp t).resolve_left (lt_irrefl _)).2
      cases V with
      | nil => contradiction
      | cons j W =>
        have z0 := (List.mem_cons.mp u0).elim Eq.le (fun a => ((List.pairwise_cons.mp w).1 _ a).le)
        exact r0.not_ge (from_single.mpr (k.trans z0))
    exact t.not_ge (show mirror f m h < j::V from List.Lex.rel (q _ a0)).le
end
end R5Z.Fee.Pieces
