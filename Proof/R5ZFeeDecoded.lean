import R5ZFeePrivateOrder
/-! 反向实装时由真价的有序形状及本名界自动生成外号表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
    [LinearOrder ν] [OrderBot ν] {A : Table} {q x m i d j : ℕ} {s : Material γ β ν} {K L : Packet γ β ν}

omit [OrderBot γ] [OrderBot β] [OrderBot ν] in
theorem leading_label (p : Desc (ofLex s).1) : ∀ u V, (ofLex s).1 = u :: V → ∀ a ∈ V, label a ≤ label u := by
  intro u V e a t
  rw [e] at p
  have l : a ≤ u := p.le t
  have h : head a ≤ head u := (Prod.Lex.le_iff.mp l).elim le_of_lt (fun v => v.1.le)
  have f : (ofLex (head a)).1 ≤ (ofLex (head u)).1 := (Prod.Lex.le_iff.mp h).elim le_of_lt (fun v => v.1.le)
  exact (Prod.Lex.le_iff.mp f).elim le_of_lt (fun v => v.1.le)

theorem OrderedPrice.bounded (p : OrderedPrice s) (l : bill s ≤ high m) {a : Heavy γ β ν}
    (u : a ∈ (ofLex s).1) {t : Tree γ β} (v : t ∈ head a :: rest a) : tagNumber t / 2 ≤ m := by
  have e := head_upper (p.legal _ u) v
  apply (high_mono (γ:=γ) (β:=β) (ν:=ν)).le_iff_le.mp
  refine le_trans (b:=bill s) (touches.mpr ?_) l
  cases y : (ofLex s).1 with
  | nil => rw [y] at u;contradiction
  | cons b V =>
    rw [y] at u
    have z := (List.mem_cons.mp u).elim (fun r => (congrArg label r).le) (leading_label p.heavy _ _ y a)
    exact ⟨b,V,rfl,le_trans (b:=label a) (by omega) z⟩

def decoded (A : Table) (m : ℕ) (K : Packet γ β ν) := rankMaterial (unrank A m) (contractPrice K)

omit [OrderBot γ] in
theorem SoundPrice.decoded_order (p : SoundPrice K) (A : Table) (m : ℕ) : OrderedPrice (decoded A m K) := by
  refine ⟨p.legal.rank (unrank_strict _ _),?_,p.sorted.2⟩
  have v : StrictMono (rankHeavy (γ:=γ) (β:=β) (ν:=ν) (unrank A m)) :=
    pair_strict (rank_tree_strict (unrank_strict _ _))
      (pair_strict (list_strict (rank_tree_strict (unrank_strict _ _))) strictMono_id)
  exact (p.sorted.1).map _ (fun _ _ w => v.monotone w)

theorem SoundPrice.decoded_table (p : SoundPrice K) (l : K ≤ high (positionOf A m)) :
    TipTable A m (decoded A m K) := by
  refine ⟨?_,leading_label (p.decoded_order A m).heavy⟩
  intro a u t v
  obtain ⟨b,w,rfl⟩ := List.mem_map.mp u
  rw [heavy_names] at v
  obtain ⟨g,y,rfl⟩ := List.mem_map.mp v
  rw [number_rank]
  exact unrank_mem (p.order.bounded (p.pay.trans_le l) w y)

omit [OrderBot γ] in
theorem SoundPrice.decoded_bill (p : SoundPrice K) (A : Table) (m : ℕ) :
    bill (decoded A m K) = rankPacket (unrank A m) K := by rw [decoded,rank_bill,p.pay]

theorem SoundPrice.decoded_bound (p : SoundPrice K) (A : Table) (m : ℕ) :
    bill (decoded A m K) ≤ high m ↔ K ≤ high (positionOf A m) := by
  rw [p.decoded_bill,← (packet_strict (unrank_strict A m)).le_iff_le (a:=K),rank_high,unrank_end]

theorem SoundPrice.decoded_repay (p : SoundPrice K) (l : K ≤ high (positionOf A m)) (u : m ∈ pathOf A x) :
    rankPacket (priceCut A x m).idxOf (bill (decoded A m K)) = K := by
  rw [p.decoded_bill]
  apply packet_back
  intro i t
  rw [← p.pay] at t
  obtain ⟨a,w,g,v,rfl⟩ := use_bill t
  exact unrank_cut u (p.order.bounded (p.pay.trans_le l) w v)
end
end R5Z.Fee.Pieces
