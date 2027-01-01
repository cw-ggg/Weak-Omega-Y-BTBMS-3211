import R5ZFeeMixedRank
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
variable (o : A.Ordered) (f : FirstFrom A 2 q d j) (a : A g q (q+d))
  (b : Active.Flat A (q+d)) (R : Receipts Invoice)
include o f a b

theorem last_plain : Active.Plain R A (q+d) := by
  obtain ⟨_,_,p,_⟩ := lastPaid a
  exact b.end_plain R p (Table.lt p.paid.1) (.inl rfl) (.inr ⟨_,(f.next o a).2⟩)

theorem flat_exit : PhysicalExit R A q d := by
  have r := (over_root f.over).1
  have t := last_plain o f a b R
  have l := Table.lt a
  have u := b.plain R l
  obtain ⟨v,H,p⟩ := late_exists a
  have tail := Active.simple_tail t u r p
  have no : ∀ ⦃m K⦄, LastPaid A q m K → 0 < K.deg → False :=
    fun ⦃_ _⦄ h z => z.ne (b l.le h.paid.1).symm
  by_cases due : DueOld A q (q+d)
  · obtain ⟨m,K,h,z⟩ := due
    have hi : H < K := lt_of_not_ge (fun k => z ((covered_iff o f p h).mp (fun ⦃_ _⦄ w => (h.high w).trans k)))
    have old := (r (Table.lt h.paid.1)).mp h.paid.1
    have low : H.q < q := (b.index le_rfl p.paid.1 old hi.le).trans_lt (Table.lt (Table.root h.paid.1))
    have e : Physical.scan (face R A q (q+d)) [] (total R A q) = laterCharge R A q (H < ·) :=
      Active.rest_eq b t p low l (fun ⦃_ _⦄ k _ => (r k).symm) (fun _ => True)
    have nz : laterCharge R A q (H < ·) ≠ [] := by
      rw [u.over_rows,ne_eq,List.map_eq_nil_iff]
      exact List.ne_nil_of_mem (a:=(K,m)) (List.mem_filter.mpr ⟨mem_rows.mpr h.paid,decide_eq_true hi⟩)
    exact ⟨tail.trans e.symm,iff_of_true ⟨_,_,h,z⟩ (lt_of_not_ge fun y => nz (e.symm.trans (scan_done y))),
      fun w => (w ⟨_,_,h,z⟩).elim,fun ⦃_ _⦄ p t => (no p t).elim⟩
  have k : Taken A q H := by
    intro i h t
    obtain ⟨_,_,w,_⟩ := lastPaid t
    exact (covered_iff o f p w).mpr (by by_contra y;exact due ⟨_,_,w,y⟩) t
  have w := p.last (f.last o) k
  have y := b le_rfl w.paid.1
  obtain ⟨empty,full⟩ := exact_cover (R:=R) w p.late _ (low_pay R w y)
  have b0 : amount (total R A q) ≤ face R A q (q+d) := by
    rw [full,low_true R w y (Table.lt p.paid.1) (.inl rfl) (.inr ⟨_,(f.next o a).2⟩)]
    have h0 : total R A q = ledger R.toSheet A q .sky := by
      by_cases z : ∃ i h, A h i q
      · obtain ⟨_,_,bit⟩ := z
        obtain ⟨_,_,h,_⟩ := lastPaid bit
        exact low_true R h (b l.le h.paid.1) (Table.lt h.paid.1) (.inl rfl) (.inr ⟨_,at_next o a⟩)
      exact no_rows R z
    rw [h0];exact amount_old _ w p.late r (.inr ⟨_,a⟩) _
  exact ⟨empty.trans (scan_done b0).symm,iff_of_false due b0.not_gt,fun _ => empty,
    fun ⦃_ _⦄ p t => (no p t).elim⟩

variable (s : Anchors A) (v : publicAt A q) (l : secondRow < g)
include s v l

theorem flat_bare : BareExit R A q d := by
  have z := s.active o v a l
  have t := last_plain o f a b R
  rcases v with rfl|v
  · have empty : earlier 2 (aboveBare R A (2+d)) = [] := by
      rw [aboveBare,t.over_rows];apply List.filter_eq_nil_iff.mpr
      intro e w r
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp w
      obtain ⟨d,m⟩ := List.mem_filter.mp k
      exact (s.at_public o (mem_rows.mp d).1 (of_decide_eq_true m)).2.not_gt (of_decide_eq_true r)
    refine ⟨?_,iff_of_false (s.noDue o a l) ?_,fun _ => empty⟩
    · rw [s.noBare o,empty];rfl
    rw [s.noBare o];exact (nilLe _).not_gt
  have w := flat_exit o f a b R
  obtain ⟨_,_,_,p⟩ := (b.plain R (Table.lt a)).bare s o b (Table.lt a).le v
  obtain ⟨_,_,j0,e⟩ := t.bare s o b le_rfl z
  have late := j0.2 (s.supplied o z a l).1
  have cost := e.late late t.above
  have first := e.early late
  have query := w.query
  have due := w.needs
  rw [tailAt,first,face,cost,p.query] at query
  rw [face,cost,p.whole,(bare_strict _ _).lt_iff_lt] at due
  exact ⟨query,due,fun b => first.symm.trans (w.closed b)⟩

theorem flat_rank (stop : ℕ → ℕ) : RankedHigh R A stop q d := by
  have t : PublicExit R A stop q d := by
    have k := flat_bare o f a b R s v l
    have r := b.public (Table.lt a).le R stop
    have u := b.public le_rfl R stop
    constructor
    · rw [publicRest,publicDue,r,u];exact k.query
    · rw [publicDue,r,u];exact k.needs
    rw [publicRest,u];exact k.closed
  have z := s.active o v a l
  have m := (s.supplied o z a l).2
  have no : ∀ ⦃m H⦄, LastPaid A q m H → 0 < H.deg → False :=
    fun ⦃_ _⦄ h z => z.ne (b (Table.lt a).le h.paid.1).symm
  refine ⟨⟨flat_exit o f a b R,t,fun ⦃_ _⦄ p h => (no p h).elim⟩,?_,fun ⦃_ _⦄ p h => (no p h).elim⟩
  exact byRank_exit t (unrank_strict A (q+d)) (unrank_pos m)
    (Active.simple_decode s o b (Table.lt a).le (b.plain R (Table.lt a)) v stop (fun ⦃_⦄ => unrank_prior m))
    (Active.simple_decode s o b le_rfl (last_plain o f a b R) (.inr z) stop (fun ⦃_⦄ => unrank_index))
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
