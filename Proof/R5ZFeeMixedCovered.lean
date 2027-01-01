import R5ZFeeMixedTrial
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}
open OY.Physical
variable {v : ℕ} {H b : Addr}
variable (o : A.Ordered) (f : FirstFrom A 2 q d j) (a : A g q (q+d))
  (p : PeakLate A q (q+d) v b) (k : Taken A q b)
include o f p

theorem covered_iff (h : LastPaid A q m H) : Taken A q b ↔ A H q (q+d) :=
  ⟨fun t => (f.last o).bound o (Table.dest h.paid.1) p.late p.paid.1 (t h.paid.1),
    fun y ⦃_ _⦄ t => (h.high t).trans (p.high le_rfl y)⟩

theorem fast (t : 1 < d) : ∃ g, A g q (q+1) ∧ b < g := by
  obtain ⟨i,g,k,l,h,n⟩ := (f.last o).diff o (Nat.lt_succ_self _) (by omega)
  obtain rfl := le_antisymm (Nat.lt_succ_iff.mp l) k
  exact ⟨_,h,(f.last o).gap o (Table.loc h) n p.late p.paid.1⟩

include k

theorem over : ∃ h, A h (q+d) (q+d+1) ∧ b < h := by
  have t := f.over.width
  rcases (show 1 ≤ d from t).eq_or_lt with rfl|t
  · have u := f.within o
    obtain rfl : j = q+1 := by omega
    have y := p.paid.1
    have eqv : v = q := le_antisymm (Nat.lt_succ_iff.mp (Table.lt y)) p.late
    subst v
    have z := f.front y
    have r := p.last (f.last o) k
    rcases (Table.loc y).atCol with old|⟨a,t,eq,_⟩
    · have fixed := early_map (d:=1) old (Table.lt old)
      rw [fixed] at z
      by_contra! n
      have s : SlotMax A (q+2) (q+1) b := ⟨z,fun ⦃_⦄ t => n _ t⟩
      obtain ⟨_,_,_,a⟩ := (over_iff o (over_root f.over).1 f.over.width).mp f.over
      rw [one_record r,one_record (top_end r s)] at a
      simp only [List.map_singleton,moved,entry,ofLex_toLex,push_at,fixed,lt_self_iff_false] at a
    subst b
    refine ⟨_,z,?_⟩
    rw [Addr.map_tip,map_left (Table.valid y).1 (Table.valid y).2.1,push_at]
    exact Addr.tip_left _ (Nat.lt_succ_self _) _ _
  obtain ⟨g,u,l⟩ := fast o f p t
  exact ⟨_,f.front u,l.trans_le (Failure.raised _ _ _)⟩

variable (s : Anchors A) (pub : publicAt A q) (hi : secondRow < g)
  {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α} {D : Cash α}
  (sib : M.Siblings A) (cash : Admissible A M D) (child : StrongChild A M.plus)
local notation "booked" => book A M D
include s a pub hi sib cash child

theorem root_bill (l : LastPaid A q m H) : total booked A q = ledger M A q .sky := by
  have u := (covered_iff o f p l).mp k
  rcases Nat.eq_zero_or_pos H.deg with t|t
  · exact low_true booked l t (Table.lt l.paid.1) (.inl rfl) (.inr ⟨_,at_next o a⟩)
  apply high_true (R:=booked) l t
  have width := f.over.width
  rcases (show 1 ≤ d from width).eq_or_lt with rfl|long
  · have step := Nat.lt_succ_iff.mp (Table.lt p.paid.1)
    have eqv : v = q := le_antisymm step p.late
    subst v
    rcases (k l.paid.1).lt_or_eq with lt|eq
    · exact over_full l t sib cash lt p.paid.1
    subst b
    have r := p.last (f.last o) k
    have top : Band A H q H := .top ⟨u,fun ⦃_⦄ y => r.high y⟩
    have z := s.active o pub a hi
    have w := f.front (s.supplied o z a hi).1
    rw [second_fixed f.start] at w
    have plus := child z ⟨⟨⟨_,a⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩,r,t⟩ w
    have reg := (step_read cash (compute A M D q H)).register l t sib
    rw [← fixed_read reg];exact reg.close l top r ((booked).pos _) le_rfl (.inr (fun h => h.1 plus))
  obtain ⟨g,h,u⟩ := fast o f p long
  exact over_full l t sib cash ((k l.paid.1).trans_lt u) h

omit p k in
theorem covered (n : ¬ DueOld A q (q+d)) :
    PhysicalExit booked A q d ∧ PublicExit booked A (priceStop A) q d := by
  obtain ⟨v,b,p⟩ := late_exists a
  have k : Taken A q b := by
    intro i h y
    obtain ⟨m,H,u,_⟩ := lastPaid y
    exact ((covered_iff o f p u).mpr (by by_contra bad;exact n ⟨_,_,u,bad⟩)) y
  have root : total booked A q = ledger M A q .sky := by
    by_cases t : ∃ i h, A h i q
    · obtain ⟨_,_,w⟩ := t
      obtain ⟨_,_,l,_⟩ := lastPaid w
      exact root_bill o f a p k s pub hi sib cash child l
    exact no_rows booked t
  have u := p.last (f.last o) k
  obtain ⟨g0,v0,h0⟩ := over o f p k
  have full : ∃ c, total booked A (q+d) = credit (ledger M A (q+d) b) [mark v c] ∧
      total booked A (q+d) = ledger M A (q+d) .sky ∧
      (0 < b.deg → (booked).owed (q+d) v b = [mark v (pureFee b.deg)]) := by
    rcases Nat.eq_zero_or_pos b.deg with z|z
    · exact ⟨_,low_pay booked u z,low_true booked u z (Table.lt u.paid.1) (.inl rfl) (.inr ⟨_,v0⟩),
        fun t => (t.ne' z).elim⟩
    have e := over_full u z sib cash h0 v0
    exact ⟨_,by rw [total_eq booked u z,e];rfl,high_true u z e,fun _ => e⟩
  obtain ⟨c,y,t,w⟩ := full
  obtain ⟨emp,face0⟩ := exact_cover u p.late c y
  have le : amount (total booked A q) ≤ face booked A q (q+d) := by
    rw [face0,t,root]
    exact amount_old M u p.late (over_root f.over).1 (.inr ⟨_,a⟩) _
  have ex : PhysicalExit booked A q d := ⟨emp.trans (scan_done le).symm,iff_of_false n le.not_gt,
    fun _ => emp,fun ⦃_ _⦄ r _ z => (n ⟨_,_,r,z⟩).elim⟩
  have z := s.active o pub a hi
  have sec := (s.supplied o z a hi).1
  have old : BareExit booked A q d := by
    rcases pub with rfl|pub
    · exact s.firstExit o sib cash a hi
    have desc : OY.Desc (aboveBare booked A (q+d)) := by
      apply paid_desc (trace_exists (A.fits (q+d)) (secondRow < ·) (q+d)).choose_spec
        (fun ⦃_ _⦄ y h => y.trans_le h)
      intro m H r h
      obtain ⟨rfl,rfl⟩ := u.unique r
      rw [w h];simp [OY.Desc]
    obtain ⟨_,_,_,_,p0⟩ := s.bare o pub sib cash
    obtain ⟨_,_,_,j0,e0⟩ := s.bare o z sib cash
    have stay : Inside A q (q+d) := .inr ⟨_,a⟩
    have q0 := Table.lt pub
    rw [Sheet.old_eq M (show ground.q < q by change 0 < q;omega) stay,
        Sheet.old_eq M (show secondRow.q < q by change 1 < q;omega) stay] at e0
    have late := j0.2 sec
    have early := e0.early late
    have cost := e0.late late desc
    have query := ex.query
    have due := ex.needs
    rw [tailAt,early,face,cost,p0.query] at query
    rw [face,cost,p0.whole,(bare_strict _ _).lt_iff_lt] at due
    exact ⟨query,due,fun _ => early.symm.trans emp⟩
  have b0 := at_next o sec
  have b1 := f.front b0
  rw [second_fixed f.start] at b1
  have h1 := StrongChild.ordinary (R:=booked) child s o pub b0 (priceStop A)
  have h2 := StrongChild.ordinary (R:=booked) child s o (.inr z) b1 (priceStop A)
  refine ⟨ex,?_,?_,?_⟩
  · rw [publicRest,publicDue,h1,h2];exact old.query
  · rw [publicDue,h1,h2];exact old.needs
  rw [publicRest,h2];exact old.closed
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
