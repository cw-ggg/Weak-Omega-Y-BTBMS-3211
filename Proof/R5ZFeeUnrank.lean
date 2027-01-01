import R5ZFeeHighExit
/-! 同一条较长次行链可以同时解出旧根和落点的实槽。名表以外采用严格递增延拓。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q r i d j x : ℕ} {h : Addr}

def unrank (A : Table) (x n : ℕ) := if t : n < (pathOf A x).length then (pathOf A x)[n]
  else x + (n - (pathOf A x).length)

theorem unrank_strict (A : Table) (x : ℕ) : StrictMono (unrank A x) := by
  intro i j u
  rw [unrank,unrank]
  split
  next k =>
    split
    next l => exact List.pairwise_iff_getElem.mp (path_sorted A x) i j k l u
    exact (path_mem.mp (List.getElem_mem k)).1.trans_le (Nat.le_add_right _ _)
  split <;> omega

theorem unrank_index (v : i ∈ pathOf A x) : unrank A x ((pathOf A x).idxOf i) = i := by
  have t := List.idxOf_lt_length_iff.mpr v
  rw [unrank,dif_pos t,List.getElem_idxOf t]

theorem unrank_pos (v : i ∈ pathOf A x) : unrank A x (positionOf A i) = i := by
  rw [← name_index v,unrank_index v]

theorem unrank_prior (u : q ∈ pathOf A x) (v : i ∈ pathOf A q) : unrank A x ((pathOf A q).idxOf i) = i := by
  rw [name_index v]
  rw [← path_before u] at v
  exact unrank_pos (List.mem_filter.mp v).1

namespace Pieces
variable {γ β ν : Type} {σ τ : ℕ → ℕ} {K : Packet γ β ν} {P : List (Slot (Packet γ β ν))}

theorem tag_back (w : τ (σ (i/2)) = i/2) : rankTag τ (rankTag σ i) = i := by
  have a : rankTag σ i / 2 = σ (i/2) := by rw [rankTag];omega
  have b : rankTag σ i % 2 = i%2 := by rw [rankTag];omega
  rw [rankTag,a,b,w];omega

theorem tip_back {t : Tip γ} (w : τ (σ ((ofLex t).1/2)) = (ofLex t).1/2) :
    rankTip τ (rankTip σ t) = t := by
  simp only [rankTip,pair,ofLex_toLex,id_eq,tag_back w];rfl

theorem packet_back (w : ∀ i, useName K i → τ (σ i) = i) : rankPacket τ (rankPacket σ K) = K := by
  have b : ((ofLex K).1.map (rankBill σ)).map (rankBill τ) = (ofLex K).1 := by
    rw [List.map_map];apply map_self
    intro a t
    have z := tip_back (t:=(ofLex (ofLex a).1).1) (w _ ⟨a,t,.inl rfl⟩)
    have u : ((ofLex (ofLex a).1).2.map (rankTree σ)).map (rankTree τ) = (ofLex (ofLex a).1).2 := by
      rw [List.map_map];apply map_self
      intro b y
      have h := tip_back (t:=(ofLex b).1) (w _ ⟨a,t,.inr ⟨b,y,rfl⟩⟩)
      simp only [Function.comp_apply,rankTree,pair,ofLex_toLex,h,id_eq];rfl
    simp only [Function.comp_apply,rankBill,pair,ofLex_toLex,z,u,id_eq];rfl
  simp only [rankPacket,pair,ofLex_toLex,b,id_eq];rfl

theorem rendered_back (p : Named A q q P) (k : privateNames A q P)
    (r : ∀ ⦃i⦄, i ∈ pathOf A q → τ ((pathOf A q).idxOf i) = i) :
    (rendered A q P).map (rankSlot τ) = P := by
  rw [rendered,List.map_map];apply map_self
  intro a t
  have e := r (p a t).2
  have v := packet_back (σ:=(pathOf A q).idxOf) (τ:=τ) (K:=(ofLex (ofLex a).2).2)
    (fun i y => r (k a t i y))
  simp only [Function.comp_apply,rankSlot,letter,mark,ofLex_toLex,e,v];rfl
end Pieces
end
end R5Z.Fee
