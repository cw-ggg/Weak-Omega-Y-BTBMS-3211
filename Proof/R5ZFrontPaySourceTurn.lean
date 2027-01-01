import R5ZFrontPaySourceCriterion
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α} {C : Cash α}
local notation "B" => book A M C

/-- Only the old debt has to be descending. Compare both credits with
    the same source debt before applying `reach`. -/
theorem turn (f : FirstFrom A 2 q d j) (o : A.Ordered) (b : A g q (q+d))
    (p : LastPaid A q m H) (z : 0 < H.deg) (n : ¬ A H q (q+d))
    (c : Accounts B A q d j) (left : OY.Desc ((B).owed q m H)) (w : PrivateRule B A q d j)
    (y : Fee.Admissible A M C) (s : Route B A q (q+d)) : ExactExit B A q d m H := by
  have t := start_at f o p n
  obtain ⟨a,T,e⟩ := Advance.due_ne _ ((B).pos _) (c.rows t z).1.valid m
  change (B).owed q m H = tag m a::T at e
  have dir := nondecreasing c f o b w p z n
  rw [e] at left dir
  have early : EarlierThan q ((B).owed (q+d) m H) :=
    fun _ v => (owed_before c.siblings y t.right z _ v).trans_le t.old
  have v : face B A q (q+d) = amount (Fee.later q (ledger M A (q+d) H)) := by
    rw [face,total_eq _ t.right z,later_credit (reduce_desc _) early];rfl
  have r : tailAt B A q (q+d) = credit (earlier q (ledger M A (q+d) H)) ((B).owed (q+d) m H) := by
    rw [tailAt,total_eq _ t.right z,earlier_credit (reduce_desc _) early];rfl
  have ret := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,b⟩
  have paid := (early_paid_for ret stay M H).trans_eq v.symm
  have bound := reply s o (f.last o) t.right t.old c.siblings y
  rw [r,total_eq _ p z,e] at bound
  have desc : OY.Desc (earlier q (ledger M A (q+d) H)) := (reduce_desc _).filter _
  have rev := (credit_strict (earlier q (ledger M A (q+d) H))).monotone dir
  obtain ⟨lt,_,cut⟩ := reach (reduce_desc _) (front_parent M p) left le_rfl (credit_desc desc left)
    (ledger_suffix M ret stay H) paid (rev.trans bound)
  rw [front_amount] at lt
  have eq := le_antisymm ((bound.trans_eq cut)) rev
  refine ⟨⟨a,T,e,lt⟩,e.trans ((credit_strict _).injective eq.symm),?_⟩
  rw [r,total_eq _ p z,e];exact eq.trans cut.symm

local notation "T" => priceBook A (Relative.cost σ A)
local notation "D" => fees σ A
theorem uncovered (s : Anchors A) (o : A.Ordered) (f : FirstFrom A 2 q d j) (v : publicAt A q)
    (b : A g q (q+d)) (u : secondRow < g) (ord : TreeOrder A)
    (p : LastPaid A q m H) (z : 0 < H.deg) (miss : ¬ A H q (q+d))
    (k : OY.Desc ((T).owed q m H)) (w : PrivateRule T A q d j) (route : Route T A q (q+d)) :
    RankedHigh D A (priceStop A) q d := by
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have pr := quote_at_source s o rt σ
  have ac : Accounts T A q d j := computed o pr.accepted (Boundary.twins s o rt ec σ) (empty_ok _ _)
    (fun _ => bill_pos _) _ _ _
  have a := R5ZFrontPaySource.turn f o b p z miss ac k w (empty_ok _ _) route
  have y := start_at f o p miss
  have pub : A publicRow 2 q := v.resolve_left ((s.positive o p.paid.1 z).2.trans_lt y.old).ne'
  have pub' := s.active o v b u
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i t => by rw [Relative.cost,if_pos t]
  have e : (D).owed q m H = (T).owed q m H := Relative.equal_owed s o eq pub p z
  have e' : (D).owed (q+d) m H = (T).owed (q+d) m H := Relative.equal_owed s o eq pub' y.right z
  have tq : total D A q = total T A q := Relative.equal_total s o eq pub
  have tz : total D A (q+d) = total T A (q+d) := Relative.equal_total s o eq pub'
  have prior : before (D).toSheet A q H = before (T).toSheet A q H := Relative.equal_before s o eq (.inl pub)
  have ph : ExactExit D A q d m H := by
    obtain ⟨c,L,t,h⟩ := a.strict
    refine ⟨⟨c,L,e.trans t,?_⟩,e.trans (a.same.trans e'.symm),?_⟩
    · rw [face,tz,prior];exact h
    rw [tailAt,face,tz,tq];exact a.query
  have need : DueOld A q (q+d) := ⟨_,_,p,miss⟩
  refine Positive.ranked o s pr ac.siblings eq f pub b u p z miss
    ⟨ph.query,iff_of_true need (exact_less p z ph),fun h => (h need).elim,?_⟩ (by rw [e];exact k)
  intro i h t _ _
  obtain ⟨rfl,rfl⟩ := p.unique t
  exact ph

/-- Only the immediately following row at a matching positive issue is
    inspected. There is no visibility assumption on the entire segment. -/
def Adjacent (A : Table) (q d j : ℕ) : Prop :=
  ∀ ⦃r m H g⦄, Entry A q d j r m H → r+1 < j → 0 < H.deg → 0 < g.deg →
    Band A H r g → LastPaid A (r+1) r g → LastPaid A (r+d+1) (r+d) (g.map (push q d)) →
    A secondRow (r+d+1) (r+d+2)

theorem private_rule (a : Adjacent A q d j) : PrivateRule T A q d j := by
  intro r m H h p _
  have v := a p.entry p.next p.pos p.level p.left p.endL p.endR
  have i : Issuer A (r+d+1) (r+d) (h.map (push q d)) :=
    ⟨⟨⟨_,p.endR.paid.1⟩,fun ⦃_⦄ u => Nat.lt_succ_iff.mp u.left⟩,p.endR,by rw [Addr.deg_map];exact p.level⟩
  exact (p.openR.1 ((price_plus i).mpr ⟨full_at_second v _ _,
    fun k => first_lt.not_ge ((mirror_low k.copy).high v)⟩)).elim

theorem of_rows (s : Anchors A) (o : A.Ordered) (f : FirstFrom A 2 q d j) (v : publicAt A q)
    (b : A g q (q+d)) (u : secondRow < g) (ord : TreeOrder A)
    (p : LastPaid A q m H) (z : 0 < H.deg) (miss : ¬ A H q (q+d))
    (k : NoTurn A q H) (w : Adjacent A q d j) (y : Route T A q (q+d)) :
    RankedHigh D A (priceStop A) q d := by
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have sib := twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ)
  obtain ⟨c,t⟩ := singleton p z k sib
  exact R5ZFrontPaySource.uncovered s o f v b u ord p z miss (by rw [t];simp [OY.Desc]) (private_rule w) y

/-- Low exits at the target force low exits at the source, even with an
    arbitrary number of intervening late payers. -/
theorem low_rank (s : Anchors A) (o : A.Ordered) (f : FirstFrom A 2 q d j)
    (v : A publicRow 2 q) (b : A g q (q+d)) (u : secondRow < g) (ord : TreeOrder A)
    (p : LastPaid A q m H) (z : 0 < H.deg) (miss : ¬ A H q (q+d))
    (a : Absorbed (D).toSheet A q (q+d) H) (low : Miss A (q+d) H) :
    RankedHigh D A (priceStop A) q d := by
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have sib := twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ)
  have w : Miss A q H := by
    intro h y
    apply (shiftMono q d).lt_iff_lt.mp
    rw [Addr.map,early_map p.paid.1 (Table.lt p.paid.1),push_right le_rfl]
    exact low (f.front y)
  have eq : ∀ i, A publicRow 2 i → quoteBody A (σ.fill A) i = Relative.cost σ A i :=
    fun i t => by rw [Relative.cost,if_pos t]
  have zero ⦃x⦄ (l : LastPaid A x m H) (k : A publicRow 2 x) (h : Miss A x H) :
      (D).owed x m H = [mark m (pureFee 0)] := by
    have t : (D).owed x m H = (T).owed x m H := Relative.equal_owed s o eq k l z
    rw [t]
    exact Advance.due_low _ ((step_read (empty_ok _ _) (compute _ _ _ _ _)).below l sib h) _ _ _
  have left := zero p v w
  exact (criterion o s f v b u p z miss σ rt sib a (by rw [left];simp [OY.Desc])).mpr
    (left.trans (zero (returned o f p miss) (s.active o (.inr v) b u) low).symm)

end R5ZFrontPaySource
