import R5ZFeeUnrank
/-! 严格保序的名次展开和实际累计、早晚父筛子及逐槽游标交换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] {σ : ℕ → ℕ}
    {q : ℕ} {D : List (Slot (Packet γ β ν))}

theorem rankTag_strict (s : StrictMono σ) : StrictMono (rankTag σ) := by
  intro i j l
  rw [rankTag,rankTag]
  rcases (show i/2 ≤ j/2 by omega).eq_or_lt with t|t
  · rw [t];omega
  have := s t;omega

theorem packet_strict (s : StrictMono σ) : StrictMono (rankPacket (γ:=γ) (β:=β) (ν:=ν) σ) := by
  have a : StrictMono (rankTip (γ:=γ) σ) := pair_strict (rankTag_strict s) strictMono_id
  have b : StrictMono (rankTree (γ:=γ) (β:=β) σ) := pair_strict a strictMono_id
  exact pair_strict (list_strict (pair_strict (pair_strict a (list_strict b)) strictMono_id)) strictMono_id

theorem slot_strict (s : StrictMono σ) : StrictMono (rankSlot (γ:=γ) (β:=β) (ν:=ν) σ) :=
  pair_strict s (letter_strict (packet_strict s))

theorem rank_amount (s : StrictMono σ) (D : List (Slot (Packet γ β ν))) :
    amount (D.map (rankSlot σ)) = (amount D).map (letter (rankPacket σ)) := by
  rw [amount,amount,walk_credit (by simp [Desc]),walk_credit (by simp [Desc]),nil_credit,nil_credit,
    ← map_reduce (letter_strict (packet_strict s)),List.map_map,List.map_map];rfl

theorem rank_scan (s : StrictMono σ) (D : List (Slot (Packet γ β ν))) (W V : List (Letter (Packet γ β ν))) :
    scan (W.map (letter (rankPacket σ))) (V.map (letter (rankPacket σ))) (D.map (rankSlot σ)) =
      (scan W V D).map (rankSlot σ) := by
  induction D generalizing V with
  | nil => rfl
  | cons a P ih =>
    have eq : credit (V.map (letter (rankPacket σ))) [cost (rankSlot σ a)] =
        (credit V [cost a]).map (letter (rankPacket σ)) := map_credit (letter_strict (packet_strict s)) V [cost a]
    rw [List.map_cons,scan,scan,eq]
    simp only [(list_strict (letter_strict (packet_strict (γ:=γ) (β:=β) (ν:=ν) s))).le_iff_le]
    split
    · exact ih _
    rfl

omit [LinearOrder γ] [LinearOrder β] [LinearOrder ν] in
theorem rank_early (s : StrictMono σ) (q : ℕ) (D : List (Slot (Packet γ β ν))) :
    earlier (σ q) (D.map (rankSlot σ)) = (earlier q D).map (rankSlot σ) := by
  have y : (fun a : Slot (Packet γ β ν) => decide ((ofLex a).1 < σ q)) ∘ rankSlot σ =
      fun a => decide ((ofLex a).1 < q) := by
    funext t;simp [rankSlot,mark,s.lt_iff_lt]
  rw [earlier,List.filter_map,y];rfl

theorem rank_late (s : StrictMono σ) (q : ℕ) (D : List (Slot (Packet γ β ν))) :
    amount (later (σ q) (D.map (rankSlot σ))) = (amount (later q D)).map (letter (rankPacket σ)) := by
  have y : (fun a : Slot (Packet γ β ν) => decide (σ q ≤ (ofLex a).1)) ∘ rankSlot σ =
      fun a => decide (q ≤ (ofLex a).1) := by
    funext t;simp [rankSlot,mark,s.le_iff_le]
  rw [later,List.filter_map,y,rank_amount s];rfl
end
end R5Z.Fee.Pieces
