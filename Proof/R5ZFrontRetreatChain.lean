import R5ZFrontYReturn

/-! §10.5. The chain here is the relative version of R5ZFeeRelay and R5ZFeeChain.
    Use the period bound and the actual interior from FirstFrom, with no check below 2. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.Failure R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open OneY.Normalization (push)
variable {α : Type} [LinearOrder α] [OrderBot α] {A B : Table} {g H h K : Addr}
  {m q r d x j i n : ℕ} {R : Receipts α} {X Y : List ℕ}

theorem forecast (f : FirstFrom A 2 q d j) : ∃ B, Forecast A B q d j := by
  obtain ⟨B,t,e,b⟩ := f.over.failed
  exact ⟨B,t,e,b⟩

theorem start_at (f : FirstFrom A 2 q d j) (o : A.Ordered) (p : LastPaid A q m H)
    (miss : ¬ A H q (q+d)) : Entry A q d j q m H :=
  (forecast f).choose_spec.matching le_rfl f.over.start p (Table.lt p.paid.1)
    (fun ⦃_ _⦄ a b => (f.last o).gap o (Table.dest p.paid.1) miss a b)

theorem inside (w : FirstFrom A 2 q d j) (o : A.Ordered) (p : A g q (q+d))
    (t : q < x) (z : x ≤ j) : Inside A q x ∧ Inside A q (x+d) := by
  have l := (w.within o).2
  exact ⟨.inr (interval o (.inr ⟨_,p⟩) t (by omega)),
    .inr ((show A.BelowCol q (q+d) from ⟨_,p⟩).trans
      (w.all_inside o p (by omega) (by omega)))⟩

theorem transfer (z : Position A q d j r x H)
    (f : FirstFrom A 2 q d j) (o : A.Ordered) (start : A g q (q+d)) (p : Entry A q d j r m H)
    (c : Accounts R A q d j) (ih : Later R A q d j r H)
    (u : OY.Trace (col A x) x (H ≤ ·) X) (v : OY.Trace (col A (x+d)) (x+d) (H ≤ ·) Y)
    (t : X < Y ∨ X = Y ∧ x < j) :
    cutTail (R.name q) (R.paid A x (H ≤ ·) X) ≤
      cutTail (R.name (q+d)) (R.paid A (x+d) (H ≤ ·) Y) := by
  have k := p.fromQ.trans_lt z.advance
  have l := z.time
  obtain ⟨b,b'⟩ := inside f o start k l
  have low := trace_limit u (fun ⦃_ _⦄ t h => z.before.high h t)
  have low' := trace_limit v (fun ⦃_ _⦄ t h => z.after.high h t)
  have upper : ∀ ⦃h a : Addr⦄, H ≤ h → h ≤ a → H ≤ a := fun ⦃_ _⦄ e y => e.trans y
  rcases t with t|⟨rfl,t⟩
  · exact (Receipts.strict_turn c.accepted c.siblings (c.valid k (by omega) z.before)
      (c.valid (by omega) (by omega) z.after) b b' u v low low' upper t _).le
  by_cases nil : X = []
  · subst X; exact le_rfl
  obtain ⟨b1,b2⟩ := inside f o start (Nat.lt_succ_of_lt k) t
  rw [show x+1+d=x+d+1 by omega] at b2
  obtain ⟨i,h,l1,y⟩ := not_not.mp (mt (trace_empty u).mpr nil)
  obtain ⟨n,K,a,l2⟩ := lastPaid y
  have hK := l1.trans l2
  obtain ⟨_,w⟩ := forecast f
  have next := w.matching k.le t a (z.before.high a.paid.1 hK)
    (fun ⦃_ _⦄ s h => (p.bound s h).trans_le hK)
  exact Receipts.pass c.accepted b b' b1 b2 u v nil low upper a _ (by omega)
    (ih z.advance hK next)

theorem direct (c : Accounts R A q d j)
    (f : FirstFrom A 2 q d j) (o : A.Ordered) (start : A h q (q+d)) (p : Entry A q d j r m H)
    (t : 0 < H.deg) (ih : Later R A q d j r H) (l : H.tip r 0 ≤ g) (v : g < H)
    (s : SlotMax A (r+1) r g)
    (s' : SlotMax A (r+1+d) (r+d) (g.map (OneY.Normalization.push q d)))
    (u : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X)
    (y : OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y)
    (e : X < Y ∨ X = Y ∧ r+1 < j) (nz : Y ≠ []) : Compared R q d r m H := by
  obtain ⟨a,b⟩ := c.rows p t
  obtain ⟨_,w⟩ := forecast f
  obtain ⟨l',v'⟩ := turn_rise w p l v
  obtain ⟨c1,c2,_⟩ := w.same_slot p.fromQ p.before p.left.paid p.old p.bound s l v s'
  have z : Position A q d j r (r+1) H := ⟨Nat.lt_succ_self _,p.before,c1,c2⟩
  have n := transfer z f o start p c ih u y e
  have b1 := R.mono.monotone p.fromQ
  have b2 := R.mono.monotone (Nat.add_le_add_right p.fromQ d)
  rw [show r+1+d = r+d+1 by omega] at s' y n
  rw [Compared,b.turned p.right (.mid s' l' v') v' y nz (R.pos _) b2,Addr.deg_map]
  by_cases ex : X = []
  · subst X
    exact (a.ended_le p.left (.mid s l v) (no_out p.left s l v u) (R.pos _) b1).trans
      (List.cons_le_cons _ (nilLe _))
  rw [a.turned p.left (.mid s l v) v u ex (R.pos _) b1]
  exact List.cons_le_cons _ n


theorem chain (c : Accounts R A q d j) (f : FirstFrom A 2 q d j) (o : A.Ordered)
    (start : A h q (q+d)) (u : PrivateRule R A q d j) (p : Entry A q d j r m H)
    (t : 0 < H.deg) : Compared R q d r m H := by
  obtain ⟨_,w⟩ := forecast f
  suffices ∀ N, j ≤ r + N → Compared R q d r m H from this j (by omega)
  intro N
  induction N generalizing r m H with
  | zero => have := p.before;omega
  | succ N aux =>
    intro bound
    have ih : Later R A q d j r H := fun ⦃_ _ _⦄ y _ e a => aux e a (by omega)
    cases w.trail p with
    | pass _ l v s s' X ne a b _ rest =>
      have k : r+1 < j := by
        cases rest with
        | stop z _ => exact z.before
        | pass z => exact z.before
      exact direct c f o start p t ih l v s s' a b (.inr ⟨rfl,k⟩) ne
    | stop _ endAt =>
      cases endAt with
      | low e =>
        obtain ⟨a,b⟩ := c.rows p t
        rw [Compared,a.low_read e _ (R.pos _)]
        exact (b.bound m (R.pos _)).1
      | full g s v _ => exact c.at_top p t w u ih s v
      | higher g b l v s s' y _ => exact c.higher p t (.mid s l v) s' y
      | strict g l v s s' X Y a b lt _ =>
        exact direct c f o start p t ih l v s s' a b (.inl lt)
          (fun e => List.not_lt_nil X (e ▸ lt))
      | no_turn g l v s s' a b k =>
        obtain ⟨l',v'⟩ := turn_rise w p l v
        rw [show r+1+d = r+d+1 by omega] at s' b
        exact c.closed p t u ih k (.mid s l v) (.mid s' l' v')
          (no_out p.left s l v a) (no_out p.right s' l' v' b)

/-- (10.6) 在 q 及 z 上分别按本名已截，故两端结余本身有序。 -/
theorem nondecreasing (c : Accounts R A q d j) (f : FirstFrom A 2 q d j) (o : A.Ordered)
    (start : A h q (q+d)) (u : PrivateRule R A q d j) (p : LastPaid A q m H)
    (t : 0 < H.deg) (miss : ¬ A H q (q+d)) : R.owed q m H ≤ R.owed (q+d) m H := by
  have e := start_at f o p miss
  obtain ⟨a,b⟩ := c.rows e t
  have z := chain c f o start u e t
  rw [Compared,Receipts.read,Receipts.read,Receipts.owed,Receipts.owed,
    Advance.fixed (R.pos _) a.valid,Advance.fixed (R.pos _) b.valid] at z
  exact z

end R5ZFrontRetreat
