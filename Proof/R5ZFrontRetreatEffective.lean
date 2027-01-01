import R5ZFrontRetreatSiblings

/-! General positive group at a public issuer. Enumerate the actual rows,
    including every intermediate degree. Keep the real reply at the last row. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5ZFrontRetreat
open OmegaY.Normalization.Scale Table
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed
noncomputable section
variable {A : Table} {q d m x j : ℕ} {H g h : Addr} {σ : Atlas}

variable (s : Anchors A) (o : A.Ordered) (k : Issuer A x m H) (base : low H m = publicRow)
local notation "middleRows" => insideRows A x (low H m) H

include k in
theorem inner {a : Row} (v : a ∈ middleRows) : a.2 = m ∧ Issued A x (low H m) a.1 := by
  obtain ⟨p,b,u⟩ := inside_iff.mp v
  have e := k.own p
  rw [e] at p
  obtain ⟨w,t,_⟩ := base_interval k.last.paid.1 k.positive p.1 b u.le
  exact ⟨e,w ▸ issued_here p t⟩

include k in
theorem degrees : (middleRows).map (fun a => a.1.deg) = List.range' 1 (H.deg-1) := by
  have order : ((middleRows).map fun a => a.1.deg).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact ((rows_asc A x).filter _).imp_of_mem fun u v e =>
      issued_rise (inner k v).2 (inner k u).2 e
  apply order.eq_of_mem_iff (List.pairwise_lt_range' 1)
  intro n
  rw [List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨a,u,rfl⟩
    have w := (inner k u).2
    have v := issued_rise (issued_here k.last.paid k.positive) w (inside_iff.mp u).2.2
    exact ⟨w.2.1,by omega⟩
  rintro ⟨l,u⟩
  obtain ⟨a,p,v,t,r⟩ := earlier_degree k.last.paid.1 l (by omega)
  exact ⟨(a,m),inside_iff.mpr ⟨⟨p,fun ⦃_⦄ y => k.direct.2 ⟨_,y⟩⟩,v,t⟩,r⟩

include s o k base

theorem partition : highRows A x = ((low H m,m) :: middleRows) ++ [(H,m)] := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  have p := k.last.paid
  obtain ⟨a,b,_⟩ := owner_low p.1 k.positive
  have y : Pays (col A x) (low H m) m := ⟨a,fun ⦃_⦄ t => k.direct.2 ⟨_,t⟩⟩
  apply List.Pairwise.eq_of_mem_iff ((rows_asc A x).filter _)
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_cons.mpr ⟨fun _ t => (inside_iff.mp t).2.1,(rows_asc _ _).filter _⟩,by simp,?_⟩
    intro a t b' u
    obtain rfl := List.mem_singleton.mp u
    rcases List.mem_cons.mp t with rfl|t
    · exact b
    exact (inside_iff.mp t).2.2
  rintro ⟨h,i⟩
  rw [List.mem_filter,mem_rows,overRow,decide_eq_true_eq,List.mem_append,List.mem_singleton,List.mem_cons,inside_iff]
  constructor
  · rintro ⟨v,w⟩
    have je : i = m := k.own v
    subst i
    have u := (s.at_public o v.1 w).1
    rw [←base] at u
    rcases u.eq_or_lt with rfl|l
    · exact .inl (.inl rfl)
    rcases (k.last.high v.1).eq_or_lt with rfl|t
    · exact .inr rfl
    exact .inl (.inr ⟨v,l,t⟩)
  have l := public_lt.trans_eq base.symm
  simp only [Prod.mk.injEq]
  rintro ((⟨rfl,rfl⟩|⟨r,t,_⟩)|⟨rfl,rfl⟩)
  · exact ⟨y,l⟩
  · exact ⟨r,l.trans t⟩
  exact ⟨p,l.trans b⟩

variable (pub : A publicRow 2 x) (u : A secondRow x (x+1))
include pub u

/-- Number, payer, and prices are consequences of the real interval. -/
theorem issuer_group (σ : Atlas) : Groups σ A x (fun _ => H.deg) (highRows A x) := by
  have h := k.positive
  have c := congrArg List.length (degrees k)
  rw [List.length_map,List.length_range'] at c
  rw [partition s o k base,← List.append_nil (((low H m,m)::middleRows) ++ [(H,m)])]
  refine .endRow (by rw [List.length_cons];omega) le_rfl (fun w => (h.ne' w).elim) ?_
    (by simp) .nil
  intro a v
  rcases List.mem_cons.mp v with rfl|v
  · refine ⟨rfl,?_⟩
    rw [chargedRow,Sheet.nominal,if_pos (owner_low k.last.paid.1 h).2.2.2,Positive.old_value pub k u σ]
    exact private_lt h _
  obtain ⟨e,z⟩ := inner k v
  refine ⟨e,?_⟩
  have p : 0 < a.1.deg := z.2.1
  rw [chargedRow,Sheet.nominal,if_neg p.ne']
  exact Prod.Lex.left _ _ (issued_rise (issued_here k.last.paid h) z (inside_iff.mp v).2.2)

omit s o base pub u in
theorem posted_middle (σ : Atlas) :
    (middleRows).flatMap (FeeStar.tagged (posted ((fees σ A)).toSheet A x)) =
      (List.range' 1 (H.deg-1)).map (fun n => mark m (pureFee n)) := by
  rw [←degrees k,List.map_map]
  suffices ∀ L : List Row, L ⊆ middleRows →
      L.flatMap (FeeStar.tagged (posted ((fees σ A)).toSheet A x)) = L.map (fun a => mark m (pureFee a.1.deg))
    from this _ (by simp)
  intro L
  induction L with
  | nil => intro;rfl
  | cons a L ih =>
    intro v
    have z := v List.mem_cons_self
    obtain ⟨e,w⟩ := inner k z
    have n : ¬ LastPaid A x a.2 a.1 := fun t => (inside_iff.mp z).2.2.not_ge (t.high k.last.paid.1)
    have p : 0 < a.1.deg := w.2.1
    rw [List.flatMap_cons,ih (fun _ y => v (List.mem_cons_of_mem _ y)),FeeStar.tagged,posted,if_neg n,Sheet.nominal,
      if_neg p.ne',e];rfl

/-- Even when the final reply splits or continues on a different payer, the
    real prefix is computable without predicting the price of that reply. -/
theorem issuer_price (σ : Atlas) :
    published (fees σ A) A (priceStop A) secondRow x = credit
      (reduce (mark m (lowFee (H.deg-1) (Pieces.high m)) ::
        (List.range' 1 (H.deg-1)).map (fun n => mark m (pureFee n))))
      (((fees σ A)).owed x m H) := by
  obtain ⟨U,r⟩ := trace_exists (A.fits x) (secondRow < ·) x
  have v : ∀ a : Row, a ∈ highRows A x ↔ secondRow < a.1 ∧ Pays (col A x) a.1 a.2 := by
    intro a;rw [highRows,List.mem_filter,mem_rows,overRow,decide_eq_true_eq,and_comm]
  have p := k.last.paid.1
  have w := owner_low p k.positive
  have y : (highRows A x).Pairwise Asc := (rows_asc _ _).filter _
  have n : ¬ LastPaid A x m (low H m) := fun l => w.2.1.not_ge (l.high p)
  rw [StrongChild.ordinary (R:=(fees σ A)) (price_child A) s o (.inr pub) u,aboveBare,later_charge _ r,
    pay_split (fees σ A) k.last r (s.positive o p k.positive).1 _ (trace_rows r y v) y v,
    partition s o k base]
  simp only [account,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,posted,if_neg n,if_pos k.last,
    Sheet.nominal,if_pos w.2.2.2,Positive.old_value pub k u σ,if_neg k.positive.ne',ending,
    List.map_singleton,List.map_nil,List.append_nil]
  rw [←posted_middle k σ];rfl

omit u in
theorem issuer_names : ((parents A x).drop 2).map (positionOf A) =
    List.replicate (H.deg+1) (positionOf A m) := by
  rw [←rows_parents,←List.map_drop,s.remove o pub,←highRows,partition s o k base]
  have c := congrArg List.length (degrees k)
  rw [List.length_map,List.length_range'] at c
  have h := k.positive
  have t : (middleRows).map Prod.snd = List.replicate (H.deg-1) m := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by rw [List.length_map,c],?_⟩
    intro b y;obtain ⟨a,v,rfl⟩ := List.mem_map.mp y
    exact (inner k v).1
  simp only [List.map_append,List.map_cons,t,List.map_replicate,List.map_nil]
  rw [show H.deg+1 = (H.deg-1+1)+1 by omega,List.replicate_succ, List.replicate_succ',List.cons_append]

/-- The old child need not exceed the last height. A full reply at the
    landing point suffices after a valid transfer. -/
theorem issuer_settled (σ : Atlas)
    (p : (fees σ A).owed x m H = [mark m (pureFee H.deg)]) :
    BilledAt (fun _ _ => tariff (fun _ => H.deg)) σ A x := by
  refine ⟨pub,?_⟩
  rw [issuer_names s o k base pub,rankedFees,issuer_price s o k base pub u σ,p]
  have w : ∀ a : Coin, a ∈ mark m (lowFee (H.deg-1) (Pieces.high m)) ::
        (List.range' 1 (H.deg-1)).map (fun n => mark m (pureFee n)) →
        a < mark m (pureFee H.deg) := by
    intro a v
    rcases List.mem_cons.mp v with rfl|v
    · exact Prod.Lex.right _ (private_lt k.positive _)
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp v
    have y := (List.mem_range'_1.mp t).2
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (show i < H.deg from by have h := k.positive;omega))
  have y := reduce_cap w
  rw [reduce_split] at y
  have a := (s.supplied o pub k.last.paid.1 (s.positive o k.last.paid.1 k.positive).1).2
  rw [show reduce [mark m (pureFee H.deg : Amount)] = [mark m (pureFee H.deg)] from rfl] at y
  rw [y,rendered,List.map_singleton]
  have z : rankSlot (pathOf A x).idxOf (mark m (pureFee H.deg) : Coin) =
        mark (positionOf A m) (pureFee H.deg) := by
    simp only [rankSlot,mark,ofLex_toLex,name_index a];rfl
  rw [z,← List.append_nil (List.replicate _ _)]
  exact .pay (a:=H.deg) le_rfl (by simp) .nil

omit pub u in
theorem effective (f : FirstFrom A 2 x d j) (v : publicAt A x) (w : A g x (x+d)) (t : secondRow < g)
    (ord : TreeOrder A) (n : ¬ A H x (x+d))
    (r : Fee.Retained (priceBook A (Relative.cost σ A)) A)
    (a : Positive.OpenAt A (x+d) (j+d-1)) (c : Route (priceBook A (Relative.cost σ A)) A x (x+d))
    (y : H < h) (b : A h (x+d) (x+d+1)) :
    RankedHigh (fees σ A) A (priceStop A) x d ∧
      BilledAt (fun _ _ => tariff (fun _ => H.deg)) σ A x := by
  have p := uncovered s o f v w t ord k.last k.positive n r (opened s o f v w t a) c
  have pay := (p.uncompressed.strict k.last k.positive n).1
  have s0 := s.active o v w t
  have z := v.resolve_left ((s.positive o k.last.paid.1 k.positive).2.trans_lt k.direct.1.left).ne'
  exact ⟨p,issuer_settled s o k base z (at_next o (s.supplied o s0 w t).1) σ
    (pay.trans (Positive.high_due (Positive.returned o f k.last n) k.positive (empty_ok _ _) y b))⟩
end
end R5ZFrontRetreat
