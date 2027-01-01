import R5ZFrontRetreatChain

/-! §10.5. Use the last real turn to an earlier payer and discharge the enlarged
    ledger on public sites. No restriction on new late rows or on the last degree. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
open OneY.Normalization (push)
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {g H h : Addr}
  {m q r d x j i n : ℕ} {M : Sheet α} {C : Cash α} {σ : Atlas}

local notation "booked" => book A M C

/-- The physical calculation in R5ZFeeLocal, for the relative first failure. -/
theorem turn (f : FirstFrom A 2 q d j) (o : A.Ordered) (b : A g q (q+d))
    (p : LastPaid A q m H) (z : 0 < H.deg) (n : ¬ A H q (q+d))
    (c : Accounts booked A q d j) (k : Retained booked A) (w : PrivateRule booked A q d j)
    (y : Admissible A M C) (s : Route booked A q (q+d)) : ExactExit booked A q d m H := by
  have t := start_at f o p n
  obtain ⟨a,T,e⟩ := Advance.due_ne _ ((booked).pos _) (c.rows t z).1.valid m
  change (booked).owed q m H = tag m a::T at e
  have left := owed_desc k p z
  have right := owed_desc k t.right z
  have dir := nondecreasing c f o b w p z n
  rw [e] at left dir
  obtain ⟨v,r⟩ := physical_split (R:=booked) t.right z t.old right (c.rows t z).2.valid
  have ret := (Outer.over_root f.over).1
  have stay : Inside A q (q+d) := .inr ⟨_,b⟩
  have paid := (early_paid_for ret stay M H).trans_eq v.symm
  have bound := s.reply o (f.last o) t.right t.old k c.siblings y
  rw [r,total_eq _ p z,e] at bound
  have desc : Desc (earlier q (ledger M A (q+d) H)) := (reduce_desc _).filter _
  obtain ⟨lt,eq,cut⟩ := reach (reduce_desc _) (front_parent M p) left dir (credit_desc desc right)
    (ledger_suffix M ret stay H) paid bound
  rw [front_amount] at lt
  refine ⟨⟨a,T,e,lt⟩,e.trans eq,?_⟩
  rw [r,total_eq _ p z,e];exact cut.symm
local notation "T" => priceBook A (Relative.cost σ A)
local notation "D" => fees σ A

/-- Only the right side before the first difference is used. -/
theorem opened (s : Anchors A) (o : A.Ordered) (f : FirstFrom A 2 q d j) (v : publicAt A q)
    (b : A g q (q+d)) (u : secondRow < g) (access : Positive.OpenAt A (q+d) (j+d-1)) :
    PrivateRule T A q d j := by
  intro r m H h p _
  have lt := p.next
  have l := p.entry.fromQ
  have child : Issuer A (r+d+1) (r+d) (h.map (push q d)) :=
    ⟨⟨⟨_,p.endR.paid.1⟩,fun ⦃_⦄ k => Nat.lt_succ_iff.mp k.left⟩,p.endR,by rw [Addr.deg_map];exact p.level⟩
  have live : Inside A (q+d) (r+d) := (Nat.add_le_add_right l d).eq_or_lt.imp_right
    (fun y => f.all_inside o b y (by omega))
  have a := s.old_paid o (.inr (s.active o v b u)) live p.entry.right.paid.1 p.pos
    (p.entry.old.trans_le (Nat.le_add_right _ _))
  have z := (registered s o child).mpr (.inr a)
  have t := access (.inr (f.all_inside o b (by omega) (by omega))) (by omega) child
  exact (p.openR.1 (price_child A z child t)).elim

/-- On public columns the paid amounts, including the two endings, are unchanged
    when nonpublic quote slots are filled. The turn is checked before unranking. -/
theorem uncovered (s : Anchors A) (o : A.Ordered) (f : FirstFrom A 2 q d j) (v : publicAt A q)
    (b : A g q (q+d)) (u : secondRow < g) (ord : TreeOrder A)
    (p : LastPaid A q m H) (z : 0 < H.deg) (miss : ¬ A H q (q+d))
    (k : Fee.Retained T A) (w : PrivateRule T A q d j) (route : Route T A q (q+d)) :
    RankedHigh D A (priceStop A) q d := by
  have ec := (closed_iff o).mpr ord
  have rt := regular s o ec
  have pr := quote_at_source s o rt σ
  have ac : Accounts T A q d j := computed o pr.accepted (Boundary.twins s o rt ec σ) (empty_ok _ _)
    (fun _ => bill_pos _) _ _ _
  have a := turn f o b p z miss ac k w (empty_ok _ _) route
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
    ⟨ph.query,iff_of_true need (exact_less p z ph),fun h => (h need).elim,?_⟩ (by rw [e];exact owed_desc k p z)
  intro i h t _ _
  obtain ⟨rfl,rfl⟩ := p.unique t
  exact ph

end R5ZFrontRetreat
