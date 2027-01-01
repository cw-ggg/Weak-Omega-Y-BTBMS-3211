import R5ZStableScanYRoots
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Letter.Word} {x d : ℕ}

theorem base_fee (r : Root s x) (a : Input s) (k : num s.val x = 8) :
    ledger s x = [Projection.mark 2 (Projection.pureFee 0)] ∧
    ranked s x = [Projection.mark 0 (Projection.pureFee 0)] := by
  classical
  obtain ⟨d,b,p,e,_,z⟩ := r.peak
  obtain rfl : d = 0 := by omega
  have n : main (code s) x publicRow = none := by
    by_contra y
    exact (lt_irrefl 8) (((r.issued a).mp y).trans_eq k)
  have c : cover (code s) 2 x = some x := cover_some.mpr ⟨r.direct,.inl rfl⟩
  have m := last_paid r.direct p
  have q : ((rows (code s) x).filter (overRow secondRow)) = [(publicRow,2)] := by
    rw [←(Fee.relative a.first).remove (code_order _) r.registered,e];rfl
  have l : ledger s x = [Projection.mark 2 (Projection.pureFee 0)] := by
    rw [ledger,published,z,if_pos rfl]
    change laterCharge _ _ _ _ = _
    obtain ⟨X,t⟩ := trace_exists ((code s).fits x) (secondRow < ·) x
    have o := (rows_asc (code s) x).filter (overRow secondRow)
    have v : ∀ u : Row, u ∈ (rows (code s) x).filter (overRow secondRow) ↔
        secondRow < u.1 ∧ Pays (col (code s) x) u.1 u.2 := by
      intro u;rw [List.mem_filter,mem_rows,and_comm,overRow,decide_eq_true_eq]
    rw [later_charge _ t,pay_split _ m t public_lt _ (trace_rows t o v) o v,q]
    have h : LastPaid (code s) x 2 publicRow := m
    simp only [account,List.flatMap_cons,List.flatMap_nil,posted,h,if_true,
      show publicRow.deg = 0 from rfl,Sheet.settleLow,show publicRow.q = 2 from rfl,c,
      true_or,Sheet.issue,n,ending,show (level 0).deg = 0 from rfl]
    rfl
  refine ⟨l,?_⟩
  change (ledger s x).map (rankSlot (pathOf (code s) x).idxOf) = _
  rw [l,r.trail];rfl

theorem bottom_only (r : Root s x) :
    (rows (code s) x).filter (rangeRows secondRow publicRow) = [(publicRow,2)] := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  obtain ⟨d,_,p,e,_⟩ := r.peak
  refine List.Pairwise.eq_of_mem_iff ((rows_asc _ _).filter _) (List.pairwise_singleton _ _) ?_
  rintro ⟨g,i⟩
  rw [List.mem_filter,e,List.mem_cons,List.mem_cons,events,List.mem_map,List.mem_singleton,rangeRows,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h,b⟩
    change secondRow < g at h
    rcases v with v|v|⟨j,_,v⟩
    · cases v;exact (first_lt.not_gt h).elim
    · cases v;exact (lt_irrefl _ h).elim
    cases v
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (level_mono.le_iff_le.mp b)
    rfl
  rintro h;cases h
  exact ⟨.inr (.inr ⟨0,List.mem_range.mpr (Nat.succ_pos _),rfl⟩),public_lt,le_rfl⟩

theorem private_fee (a : Input s) (r : Root s x) (p : (code s).Peak x (level (d+1)) 2)
    (t : after (code s) x < Fee.limit x 2 (level (d+1)))
    (v : Forest.Relative.Readable (code s) Forest.original)
    (finish : outerStop s.val x = ystop s.val x) :
    ranked s x = [Projection.mark 0 (Projection.lowFee d (quote s x))] ∧
    unbillAll (quote s x) = readBundles (code s) (priceStop (code s))
      (Forest.original.fill (code s)) x 2 (level (d+1)) := by
  classical
  have m := last_paid r.direct p
  have u : Issuer (code s) x 2 (level (d+1)) := ⟨r.direct,m,Nat.succ_pos _⟩
  have no : ¬ (receipts s).plus x := fun b => ((price_plus u).mp b).1 t
  have done : ¬ Continued (code s) x (level (d+1)) := by
    rintro ⟨_,_,l,b⟩;exact l.not_ge (m.high b)
  have last : ¬ LastPaid (code s) x 2 publicRow := fun b =>
    (level_mono (Nat.succ_pos d)).not_ge (b.high p.bit)
  have stop : ¬ CollectLow (code s) x 2 (priceStop (code s) x) publicRow := by
    intro y
    exact (lt_irrefl _) (((r.span.span _).mp y.1.1).2.trans_eq (finish.symm.trans r.cut))
  have owner : main (code s) x publicRow = some (level (d+1)) :=
    main_some.mpr ⟨⟨m.paid,Nat.succ_pos _,rfl⟩,fun _ z => m.high z.1.1⟩
  have c : cover (code s) 2 x = some x := cover_some.mpr ⟨r.direct,.inl rfl⟩
  have l : ledger s x = [Projection.mark 2 (Projection.lowFee d ((receipts s).packet x))] := by
    rw [ledger,published,principal_iff.mpr u]
    change (if (receipts s).plus x then _ else privatePay _ _ _ _ _ _ publicRow) = _
    rw [if_neg no,privatePay,if_neg stop,credit_nil,privateBill,bottom_only r]
    simp only [account,List.flatMap_cons,List.flatMap_nil,posted,if_neg last,Sheet.nominal,
      show publicRow.deg = 0 from rfl,if_true,Sheet.old,show publicRow.q = 2 from rfl,c,
      Sheet.issue,owner,if_neg (not_or_intro done no)]
    rfl
  obtain ⟨_,_,back,pay⟩ := v.2.1 u r.registered t
  have e := pay (y:=x) (by rw [r.trail];simp)
  rw [price_owner u (Fee.relative a.first) (code_order _) r.registered] at e
  refine ⟨?_,back⟩
  change (ledger s x).map (rankSlot (pathOf (code s) x).idxOf) = _
  rw [l]
  change [Projection.mark ((pathOf (code s) x).idxOf 2) (Projection.lowFee d
    (rankPacket (pathOf (code s) x).idxOf (Pieces.bill (fromPrice (code s) (quote s) x))))] = _
  rw [show (pathOf (code s) x).idxOf 2 = 0 by rw [r.trail];rfl]
  exact congrArg (fun k => [Projection.mark 0 (Projection.lowFee d k)]) e
end R5ZStableScanY
