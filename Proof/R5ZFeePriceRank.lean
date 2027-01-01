import R5ZFeePriceCut
/-! §7.1 把压名后的私段还原到原父号。`bill` 在重片和尾幂两支都与重编交换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {m i x : ℕ} {σ τ : ℕ → ℕ}
  {γ β ν : Type} {a : Heavy γ β ν} {s : Material γ β ν}

def rankHeavy (σ : ℕ → ℕ) : Heavy γ β ν → Heavy γ β ν :=
  pair (rankTree σ) (pair (List.map (rankTree σ)) id)

def rankMaterial (σ : ℕ → ℕ) : Material γ β ν → Material γ β ν := pair (List.map (rankHeavy σ)) id

theorem number_rank (σ : ℕ → ℕ) (t : Tree γ β) : tagNumber (rankTree σ t) / 2 = σ (tagNumber t / 2) := by
  change rankTag σ (tagNumber t) / 2 = _
  rw [rankTag];omega

theorem heavy_names (σ : ℕ → ℕ) (a : Heavy γ β ν) :
    head (rankHeavy σ a) :: rest (rankHeavy σ a) = (head a :: rest a).map (rankTree σ) := rfl

theorem rank_wrap [LinearOrder β] [OrderBot β] (σ : ℕ → ℕ) (a : Heavy γ β ν) :
    wrap (rankHeavy σ a) = rankBill σ (wrap a) := by
  simp only [rankHeavy,rankTree,rankBill,pair,wrap,head,rest,ordinary,Private.bill,ofLex_toLex,id_eq]
  by_cases t : (ofLex (ofLex a).1).2 = ⊥ <;> simp only [t,if_true,if_false];rfl

theorem rank_bill [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν] (σ : ℕ → ℕ) (s : Material γ β ν) :
    bill (rankMaterial σ s) = rankPacket σ (bill s) := by
  simp only [bill,rankMaterial,rankPacket,pair,ofLex_toLex,id_eq,List.map_map,List.map_eq_nil_iff]
  have e : wrap ∘ (rankHeavy σ : Heavy γ β ν → _) = rankBill σ ∘ wrap := funext (rank_wrap σ)
  rw [e]

theorem rank_high [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    (σ : ℕ → ℕ) (i : ℕ) : rankPacket (γ:=γ) (β:=β) (ν:=ν) σ (high i) = high (σ i) := by
  have e : rankTag σ (2*i) = 2*σ i := by simp [rankTag]
  simp only [rankPacket,high,rankBill,pair,rankTip,ofLex_toLex,e,List.map_singleton,id_eq];rfl

variable [LinearOrder γ] [LinearOrder β]

theorem rank_tree_strict (u : StrictMono σ) : StrictMono (rankTree (γ:=γ) (β:=β) σ) :=
  pair_strict (pair_strict (rankTag_strict u) strictMono_id) strictMono_id

theorem Legal.rank (k : Legal s) (u : StrictMono σ) : Legal (rankMaterial σ s) := by
  intro b w
  obtain ⟨a,y,rfl⟩ := List.mem_map.mp w
  rw [legal,heavy_names]
  exact List.Pairwise.map _ (fun _ _ h => (rank_tree_strict u).monotone h) (k a y)

variable [LinearOrder ν]

theorem rank_material_strict (u : StrictMono σ) : StrictMono (rankMaterial (γ:=γ) (β:=β) (ν:=ν) σ) :=
  pair_strict (list_strict (pair_strict (rank_tree_strict u) (pair_strict (list_strict (rank_tree_strict u)) strictMono_id))) strictMono_id
end
end R5Z.Fee.Pieces
