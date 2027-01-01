import R5ZFeePriceRank
/-! §7.1 将整份非纯私价反拆成有序重片及普通指数，包含只有有限裸尾的情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [OrderBot β]
    {a : Billed γ β ν} {s : Material γ β ν} {K : Packet γ β ν}

def goodPrice (a : Billed γ β ν) := Private.Good (ofLex (ofLex a).1).1 (ofLex (ofLex a).1).2

def restoreHeavy (a : Billed γ β ν) : Heavy γ β ν :=
  let p := (ofLex a).1
  let G := (ofLex p).1
  let V := (ofLex p).2
  let c := Private.contract G V
  toLex (c.headD (Private.leaf β G),toLex (c.tail,(ofLex a).2))

theorem restore_spec (a : Billed γ β ν) :
    head (restoreHeavy a) :: rest (restoreHeavy a) = Private.contract (ofLex (ofLex a).1).1 (ofLex (ofLex a).1).2 ∧
    wrap (restoreHeavy a) = a := by
  obtain ⟨t,W,e,y⟩ := Private.bill_contract (ofLex (ofLex a).1).1 (ofLex (ofLex a).1).2
  simp only [restoreHeavy,wrap,head,ordinary,rest,ofLex_toLex,e,List.headD_cons,List.tail_cons,y]
  exact ⟨trivial,rfl⟩

theorem restore_legal (p : goodPrice a) : legal (restoreHeavy a) := by
  rw [legal,(restore_spec _).1];exact Private.contract_desc p

variable [LinearOrder ν] [OrderBot ν]

structure SoundPrice (K : Packet γ β ν) : Prop where
  positive : ⊥ < K
  trees : Desc (ofLex K).1
  good : ∀ a ∈ (ofLex K).1, goodPrice a
  exponents : Desc (ofLex K).2

def contractPrice (K : Packet γ β ν) : Material γ β ν :=
  toLex ((ofLex K).1.map restoreHeavy, if (ofLex K).1 = [] then debit [⊥] (ofLex K).2 else (ofLex K).2)

theorem SoundPrice.legal (k : SoundPrice K) : Legal (contractPrice K) := by
  intro a h
  obtain ⟨b,w,rfl⟩ := List.mem_map.mp h
  exact restore_legal (k.good _ w)

theorem SoundPrice.pay (k : SoundPrice K) : bill (contractPrice K) = K := by
  have a : ((ofLex K).1.map restoreHeavy).map wrap = (ofLex K).1 := by
    rw [List.map_map];exact map_self (fun _ _ => (restore_spec _).2)
  simp only [contractPrice,bill,ofLex_toLex,a,List.map_eq_nil_iff]
  split
  next h =>
    have u : [⊥] ≤ (ofLex K).2 := by
      cases t : (ofLex K).2 with
      | nil =>
        have e : K = ⊥ := ofLex.injective (Prod.ext h t)
        exact (k.positive.ne' e).elim
      | cons => exact from_single.mpr bot_le
    rw [credit_debit u k.exponents];rfl
  rfl

theorem SoundPrice.sorted (k : SoundPrice K) : Desc (ofLex (contractPrice K)).1 ∧ Desc (ofLex (contractPrice K)).2 := by
  constructor
  · change Desc ((ofLex K).1.map restoreHeavy)
    rw [Desc,List.pairwise_map]
    refine k.trees.imp_of_mem ?_
    intro a b x y t
    by_contra! z
    have h := wrap_lt (restore_legal (k.good _ x)) z
    rw [(restore_spec _).2,(restore_spec _).2] at h
    exact h.not_ge t
  rw [contractPrice,ofLex_toLex]
  split
  · exact debit_desc k.exponents _
  exact k.exponents
end
end R5Z.Fee.Pieces
