import R5ZFeePublishMove
/-! 主点筛上的实付前缀完全同父。来自位置更晚的低接只会接到严格更早的父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2020000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}

theorem Pieces.Issuer.own (p : Pieces.Issuer A x m h) (v : Pays (col A x) g i) : i = m :=
  le_antisymm (p.direct.2 ⟨_,v.1⟩) (payer_antitone (A.fits x) v p.last.paid (p.last.high v.1))

theorem whole_same (p : Pieces.Issuer A x m h) (b c : Addr) :
    (rows A x).filter (rangeRows b c) =
      ((((block A m x).filter (fun h => decide (h ≤ c))).filter (aboveGate b)).map fun h => (h,m)) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff ((rows_asc _ _).filter _)
    ((((block_sorted A m x).filter _).filter _).map _ (fun _ _ e => e))
  rintro ⟨g,i⟩
  simp only [List.mem_filter,mem_rows,rangeRows,decide_eq_true_eq,List.mem_map,block_mem,aboveGate,Prod.mk.injEq]
  constructor
  · rintro ⟨w,u,k⟩
    obtain rfl := p.own w;exact ⟨_,⟨⟨w,k⟩,u⟩,rfl,rfl⟩
  rintro ⟨_,⟨⟨v,w⟩,y⟩,rfl,rfl⟩;exact ⟨v,y,w⟩

theorem account_hand (M : Sheet α) (A : Table) (x r : ℕ) (L : List Addr) :
    account (posted M A x) mark (L.map fun h => (h,r)) = (hand M A x r L).map (mark r) := by
  rw [hand,cashAt,account,account,← map_reduce (mark_strict r)]
  congr 1
  induction L with
  | nil => rfl
  | cons h L ih => rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,ih];simp

theorem private_prior (k : Pieces.Issuer A (r+1) r g) (R : Receipts α) (H b : Addr) :
    privateBill R A (r+1) b (H.tip r 0) = (lowPrior R.toSheet A r H (aboveGate b)).map (mark r) := by
  rw [privateBill,whole_same k,account_hand];rfl

theorem collect_post (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) :
    CollectLow A (r+1) r (post A r H) (H.tip r 0) ↔ link A r H = some (post A r H) := by
  constructor
  · intro v;exact (post_link o p t a).mpr ⟨rfl,v.1.1,v.2.2.bit⟩
  intro y
  obtain ⟨_,seg⟩ := sections_spec p t a
  have u := (seg.locate p t o a y).2
  exact ⟨u.direct,u.lowest,u.atRoot⟩

local notation "booked" => book A M C

theorem post_pay (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (st : stop (r+1) = post A r H) (b : Addr) :
    published booked A stop b (r+1) = credit ((lowPrior M A r H (aboveGate b)).map (mark r))
      ((booked).atRow r H).later := by
  have k : Pieces.Issuer A (r+1) r g := ⟨(s.source p l w).2.1,l,w⟩
  rw [published,principal_iff.mpr k]
  dsimp only
  have n' : ¬ (booked).plus (r+1) := n
  rw [if_neg n',privatePay,s.low_address p,private_prior k,st]
  split
  next v =>
    have y := (collect_post o p t a).mp v
    obtain ⟨_,seg⟩ := sections_spec p t a
    have u := (seg.locate p t o a y).2
    obtain ⟨X,e⟩ := trace_exists (A.fits (post A r H)) (H ≤ ·) (post A r H)
    rw [u.over_fee p t,back_paid ret l w n y e,later_charge _ e];rfl
  next v =>
    have z : ¬ (A.BelowCol (r+1) (post A r H) ∧ A (H.tip r 0) r (post A r H)) :=
      fun h => v ((collect_post o p t a).mpr ((post_link o p t a).mpr ⟨rfl,h⟩))
    rw [idle_post o p t a l w n z];rfl
end
end R5Z.Fee
