import R5ZFeeEffect
/-! 全部副列低片用原父名表展开。展开、按首次无树分组与重新计价交换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q d x f m r : ℕ} {h g : Addr}
  {γ β ν : Type} {V : List (Bundle γ β ν)} {D : Fill γ β ν} {stop : ℕ → ℕ}

def rankBundle (σ : ℕ → ℕ) : Bundle γ β ν → Bundle γ β ν := pair (List.map (rankTree σ)) id

theorem gather_rank (σ : ℕ → ℕ) (V : List (Bundle γ β ν)) :
    gather (V.map (rankBundle σ)) = rankMaterial σ (gather V) := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    obtain ⟨⟨L,e⟩,rfl⟩ := toLex.surjective x
    cases L with
    | nil =>
      change toLex ([],e::((V.map (rankBundle σ)).map fun y => (ofLex y).2)) = toLex ([],e::V.map (fun y => (ofLex y).2))
      rw [List.map_map];rfl
    | cons t L =>
      change toLex (rankHeavy σ (toLex (t,toLex (L,e))) :: (ofLex (gather (V.map (rankBundle σ)))).1,
        (ofLex (gather (V.map (rankBundle σ)))).2) = _
      rw [ih];rfl

theorem packet_rank (q d : ℕ) : rankPacket (γ:=γ) (β:=β) (ν:=ν) (push q d) = PacketMap.packet q d := by
  have e : rankTag (push q d) = push (2*q) (2*d) := by
    funext i;unfold rankTag push;split <;> split <;> omega
  simp only [rankPacket,rankBill,rankTree,rankTip,e];rfl

def openedBodies [LinearOrder ν] [OrderBot ν] (A : Table) (stop : ℕ → ℕ) (D : Fill γ β ν) (f m : ℕ) (h : Addr) :=
    (readBundles A stop D f m h).map (rankBundle (unrank A m))

theorem bundle_strict [LinearOrder γ] [LinearOrder β] [LinearOrder ν] {σ : ℕ → ℕ} (t : StrictMono σ) :
    StrictMono (rankBundle (γ:=γ) (β:=β) (ν:=ν) σ) := pair_strict (list_strict (rank_tree_strict t)) strictMono_id

variable [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]

theorem bill_rank (σ : ℕ → ℕ) (V : List (Bundle γ β ν)) :
    issueBill (V.map (rankBundle σ)) = rankPacket σ (issueBill V) := by
  rw [issueBill,gather_rank,rank_bill];rfl

theorem absolute_bodies (p : Issuer A f m h) (D : Fill γ β ν) :
    absoluteQuote A (quoteAll A stop D) f m = issueBill (openedBodies A stop D f m h) := by
  rw [absoluteQuote,quote_at p,openedBodies,bill_rank]

variable [LinearOrder γ] [OrderBot γ]

theorem SortedBodies.opened (k : SortedBodies A stop D) (p : Issuer A f m h) (u : after A f < limit f m h) :
    fromPrice A (quoteAll A stop D) f = gather (openedBodies A stop D f m h) := by
  rw [k.material p u,openedBodies,gather_rank]

theorem SortedBodies.expanded (k : SortedBodies A stop D) (p : Issuer A f m h) (u : after A f < limit f m h) :
    cells (fromPrice A (quoteAll A stop D) f) = (openedBodies A stop D f m h).map asCell := by
  rw [k.opened p u,gather_cells]
  exact List.Pairwise.map _ (fun _ _ v => (bundle_strict (unrank_strict A m)).monotone v) (k p u).between
end
end R5Z.Fee.Pieces
