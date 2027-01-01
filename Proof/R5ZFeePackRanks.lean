import R5ZFeeTipMaterial
/-! 按 §4.1 的名次写出付款父、D/S 两类私价头及每片被保留的其余树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {γ β ν : Type} {A B : Table} {i m x f q d j k n : ℕ} {h : Addr}
    {a : Billed γ β ν} {K : Packet γ β ν} {σ τ : ℕ → ℕ}

def rankTag (σ : ℕ → ℕ) (i : ℕ) := 2 * σ (i/2) + i%2

def rankTip (σ : ℕ → ℕ) : Tip γ → Tip γ := pair (rankTag σ) id

def rankTree (σ : ℕ → ℕ) : Tree γ β → Tree γ β := pair (rankTip σ) id

def rankBill (σ : ℕ → ℕ) : Billed γ β ν → Billed γ β ν :=
  pair (pair (rankTip σ) (List.map (rankTree σ))) id

def rankPacket (σ : ℕ → ℕ) : Packet γ β ν → Packet γ β ν := pair (List.map (rankBill σ)) id

def rankSlot (σ : ℕ → ℕ) (t : Slot (Packet γ β ν)) : Slot (Packet γ β ν) :=
  mark (σ (ofLex t).1) (letter (rankPacket σ) (ofLex t).2)

theorem rank_push (w : τ (push q d (i/2)) = push k n (σ (i/2))) :
    rankTag τ (push (2*q) (2*d) i) = push (2*k) (2*n) (rankTag σ i) := by
  rw [rankTag,rankTag]
  have e : push (2*q) (2*d) i / 2 = push q d (i/2) := by
    unfold push;split <;> split <;> omega
  have b : push (2*q) (2*d) i % 2 = i%2 := by unfold push;split <;> omega
  rw [e,b,w];unfold push;split <;> split <;> omega

theorem rank_tip_push {t : Tip γ} (w : τ (push q d ((ofLex t).1/2)) = push k n (σ ((ofLex t).1/2))) :
    rankTip τ (PacketMap.label q d t) = PacketMap.label k n (rankTip σ t) := by
  simp only [rankTip,pair,PacketMap.label,ofLex_toLex,id_eq,rank_push w]

theorem rank_packet_push (w : ∀ i, useName K i → τ (push q d i) = push k n (σ i)) :
    rankPacket τ (PacketMap.packet q d K) = PacketMap.packet k n (rankPacket σ K) := by
  have h : ((ofLex K).1.map (PacketMap.billed q d)).map (rankBill τ) =
      ((ofLex K).1.map (rankBill σ)).map (PacketMap.billed k n) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro b v
    have x := rank_tip_push (t:=(ofLex (ofLex b).1).1) (w _ ⟨b,v,.inl rfl⟩)
    have e : ((ofLex (ofLex b).1).2.map (PacketMap.tree q d)).map (rankTree τ) =
        ((ofLex (ofLex b).1).2.map (rankTree σ)).map (PacketMap.tree k n) := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro t u
      have z := rank_tip_push (t:=(ofLex t).1) (w _ ⟨b,v,.inr ⟨t,u,rfl⟩⟩)
      simp only [Function.comp_apply,PacketMap.tree,rankTree,pair,ofLex_toLex,z]
    simp only [Function.comp_apply,PacketMap.billed,rankBill,pair,ofLex_toLex,x,e]
  simp only [rankPacket,PacketMap.packet,pair,ofLex_toLex,h]

theorem rank_slot_push {t : Slot (Packet γ β ν)} (p : τ (push q d (ofLex t).1) = push k n (σ (ofLex t).1))
    (w : ∀ i, useName (ofLex (ofLex t).2).2 i → τ (push q d i) = push k n (σ i)) :
    rankSlot τ (shift q d (PacketMap.packet q d) t) = shift k n (PacketMap.packet k n) (rankSlot σ t) := by
  simp only [rankSlot,shift,mark,letter,ofLex_toLex,p,rank_packet_push w]

def rendered (A : Table) (x : ℕ) (D : List (Slot (Packet γ β ν))) := D.map (rankSlot (pathOf A x).idxOf)
end
end R5Z.Fee.Pieces
