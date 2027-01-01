import R5ZFeeRankRead
/-! §4.1 公用头首名 S_j 与删去两裸后的实费同时压名。保留全部可见公用列的先后。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {γ β ν : Type} {A B : Table} {i m x q d j : ℕ} {h : Addr}
    [LinearOrder γ] [LinearOrder β] [LinearOrder ν]
    {R T : Receipts (Packet γ β ν)} {stop stop' : ℕ → ℕ}

def publicTag (A : Table) (x : ℕ) := 2*(positionOf A x - 1)+1

theorem public_payer (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (u : Pays (col A x) secondRow i) : publicTag A x = 2*((pathOf A x).idxOf i)+1 := by
  have e : i ∈ pathOf A x := by rw [(s.chain o z u).2];simp
  rw [name_index e,publicTag,positionOf,(s.chain o z u).2,List.length_append,List.length_singleton,
    Nat.add_sub_cancel,positionOf]

theorem public_tag_move (r : Ranked A B q d R T stop stop') (k : q < x) (l : x ≤ q+d)
    (z : A publicRow 2 x) : publicTag B (x+d) =
      push (2*positionOf A q) (2*gapWidth A B q d x) (publicTag A x) := by
  have eq := (r.byRank k l z).2.2.1
  rw [publicTag,publicTag,eq,gapWidth]
  split
  next v => have := name_strict v;unfold push;split <;> omega
  unfold push;split <;> omega

abbrev PublicHead (γ β ν : Type) := Lex (ℕ × List (Slot (Packet γ β ν)))

def publicHead (R : Receipts (Packet γ β ν)) (A : Table) (stop : ℕ → ℕ) (x : ℕ) : PublicHead γ β ν :=
  toLex (publicTag A x,rankedFees R A stop x)

def headMove (q d : ℕ) : PublicHead γ β ν → PublicHead γ β ν :=
  pair (push (2*q) (2*d)) (List.map (renumber q d))

theorem Ranked.heads (r : Ranked A B q d R T stop stop') (k : q < x) (l : x ≤ q+d)
    (z : A publicRow 2 x) : publicHead T B stop' (x+d) =
      headMove (positionOf A q) (gapWidth A B q d x) (publicHead R A stop x) := by
  rw [publicHead,public_tag_move r k l z,(r.byRank k l z).2.2.2];rfl

theorem Ranked.heads_list (r : Ranked A B q d R T stop stop') (a : A.n = q+d+1) :
    (publicSites T B (q+d) stop').map (publicHead T B stop') =
      (publicSites R A q stop).map (fun x => headMove (positionOf A q) (gapWidth A B q d x)
        (publicHead R A stop x)) := by
  rw [r.physical.positions,List.map_map]
  apply List.map_congr_left
  intro i v
  obtain ⟨u,h⟩ := List.mem_filter.mp v
  obtain ⟨t,m⟩ := mem_sites.mp u
  exact r.heads m.left (by omega) (of_decide_eq_true h).1

theorem head_strict (q d : ℕ) : StrictMono (headMove (γ:=γ) (β:=β) (ν:=ν) q d) :=
  pair_strict (pushMono _ _) (list_strict (shift_strict _ _ (PacketMap.relabel q d).strict))
end
end R5Z.Fee.Pieces
