import R5ZFeePlusCopy
/-! 从压名报价核查星号片。只对未触本名者读取私价，单一空双裸直接按本名移动。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g l : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
  {K L : ℕ → Packet γ β ν} {s : Material γ β ν}
local notation "μ" => push q d

theorem terminal_issuer (t : Direct A l.q f) (u : main A f l = some H) (n : ¬ Continued A f H) :
    Issuer A f l.q H := by
  have e := (main_some.mp u).1
  exact ⟨t,⟨e.1,fun ⦃_ _⦄ v => le_of_not_gt fun y => n ⟨_,_,y,v⟩⟩,e.2.1⟩

theorem PriceSource.accepted (k : PriceSource A K) : (priceSheet A K).Accepted A :=
  accepts (fun ⦃_ _ _⦄ d l p => (k.individual ⟨d,l,p⟩).max)

theorem PriceSource.before (k : PriceSource A K) (v : Issuer A f m h) (w : Inside A f q) :
    ∀ a ∈ (ofLex (fromPrice A K f)).1, ∀ t ∈ head a::rest a, tagNumber t < 2*q := by
  intro a y t e
  have low := (Table.lt v.last.paid.1).trans_le (w.elim Eq.le (fun u => u.left.le))
  rw [from_price v] at y
  split at y
  next u =>
    obtain ⟨p,b⟩ := k v u
    have z := p.decoded_order A m
    have l := z.bounded ((p.decoded_bound A m).mpr b.le) y e
    omega
  obtain rfl := List.mem_singleton.mp y
  obtain rfl := List.mem_singleton.mp e
  change 2*m < 2*q; omega

omit [LinearOrder ν] [OrderBot ν] [OrderBot γ] [OrderBot β] in
theorem Legal.copy (p : Legal s) (q d : ℕ) : Legal (PacketMap.material q d s) := by
  intro a y
  obtain ⟨b,v,rfl⟩ := List.mem_map.mp y
  have z : StrictMono (PacketMap.tree (γ:=γ) (β:=β) q d) :=
    pair_strict (pair_strict (pushMono _ _) strictMono_id) strictMono_id
  change Desc ((head b :: rest b).map (PacketMap.tree q d))
  exact (p _ v).map _ (fun _ _ u => z.monotone u)

omit [OrderBot γ] [OrderBot β] in
theorem Legal.append_unit (p : Legal s) : Legal (extra s) := p

def absoluteQuote (A : Table) (K : ℕ → Packet γ β ν) (f m : ℕ) := rankPacket (unrank A m) (K f)

theorem PriceSource.copied (k : PriceSource A K) (v : PriceSource B L) (w : Window A B q d g)
    (a : A.n = q+d+1) (b : B.n = q+d+d+1) (p : 0 < q) (t : q < f) (u : Issuer A f m H)
    (r : after A f < limit f m H → absoluteQuote B L (f+d) (μ m) = PacketMap.packet q d (absoluteQuote A K f m)) :
    fromPrice B L (f+d) = PacketMap.material q d (fromPrice A K f) := by
  have l : f ≤ q+d := by have := Table.bound u.last.paid.1;omega
  have y := principal_copy w a b t l
  rw [principal_iff.mpr u,Option.map_some] at y
  have z : Issuer B (f+d) (μ m) (H.map (μ)) := principal_iff.mp y
  apply bill_inj (v.legal _) ((k.legal _).copy q d)
  rw [PacketMap.bill_eq,from_price z,from_price u]
  by_cases h : after A f < limit f m H
  · have j := (test_copy w a b p t.le m H).mpr h
    rw [if_pos h,if_pos j,(v z j).1.decoded_bill,(k u h).1.decoded_bill]
    exact r h
  have j := mt (test_copy w a b p t.le m H).mp h
  rw [if_neg h,if_neg j,at_name,at_name,PacketMap.name]
end
end R5Z.Fee.Pieces
