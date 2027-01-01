import R5ZFeeGateContents
/-! 当前组追加的空副列给原始价格多一枚单宿主。严格未触名的旧号都早于本父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A B : Table} {q d x i u v m f y : ℕ} {g h : Addr} {γ β ν : Type}
    [LinearOrder ν] [OrderBot ν] {D E : Fill γ β ν}

theorem extra_bodies (w : Window A B q d g) (o : A.Ordered) (k : Local A q)
    (t : ExtraCopy A B q d i h) (y : SharedFills A q d D E) :
    readBundles A (priceStop A) D i q h = readBundles B (priceStop B) E i q h ++ [blank γ β ν] := by
  rw [readBundles,readBundles,t.copies,List.map_append,List.map_singleton,read_blank]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ j
  have a := (raw_ranges w.ord t.prior).range j
  have b := a.2.trans_eq t.stop
  have c : (u,v) ∈ rawRanges A i q h := by rw [t.copies];exact List.mem_append_left _ j
  apply y.before w.same o t.raised t.strict c b
  intro r
  have n := ((raw_ranges o t.strict).range c).1
  exact copy_signal o k t.raised.direct.1.left.le t.raised t.strict n.starts (r.trans_le n.bound)

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
    {K : ℕ → Packet γ β ν}
local notation "src" => quoteAll A (priceStop A) D
local notation "dst" => quoteAll B (priceStop B) E

theorem extra_material (w : Window A B q d g) (o : A.Ordered) (k : Local A q)
    (t : ExtraCopy A B q d i h) (y : SharedFills A q d D E)
    (left : SortedBodies A (priceStop A) D) (right : SortedBodies B (priceStop B) E) :
    fromPrice A src i = extra (fromPrice B dst i) := by
  rw [left.material t.raised t.strict,right.material t.old t.prior,extra_bodies w o k t y,
    gather_extra,unrank_before w.same w.last.earlier]
  rfl

theorem PriceSource.fixed (s : PriceSource A K) (p : Issuer A i q h) (r : after A i < limit i q h) :
    PacketMap.material q d (fromPrice A K i) = fromPrice A K i := by
  have e := (s.individual p).openPrice r
  apply PacketMap.early
  intro a k t v
  have b := head_upper (s.legal _ _ k) v
  have z : label a < 2*q := by
    by_contra! w
    have y : OrderedPrice (fromPrice A K i) := by
      rw [from_price p,if_pos r];exact (s p r).1.decoded_order _ _
    apply e.2
    cases u : (ofLex (fromPrice A K i)).1 with
    | nil => rw [u] at k;contradiction
    | cons c V =>
      rw [u] at k
      have j := (List.mem_cons.mp k).elim (fun s => (congrArg label s).le) (leading_label y.heavy _ _ u a)
      exact ⟨_,_,u,w.trans j⟩
  exact b.trans_lt z
end
end R5Z.Fee.Pieces
