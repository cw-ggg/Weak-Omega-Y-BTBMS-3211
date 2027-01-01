import R5ZFeeTipHeads
/-! 高位星号片中，每个直接孩子都严格越过旧门。所有可见直接公用头用同一个严格保序的名次变换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν]
    {A B : Table} {i m x q d j : ℕ} {h : Addr}
    {R T : Receipts (Packet γ β ν)} {stop stop' : ℕ → ℕ}

def directSites (R : Receipts (Packet γ β ν)) (A : Table) (q : ℕ) (stop : ℕ → ℕ) :=
  (publicSites R A q stop).filter (fun x => decide (Direct A q x))

def directHeads (R : Receipts (Packet γ β ν)) (A : Table) (q : ℕ) (stop : ℕ → ℕ) :=
  (directSites R A q stop).map (publicHead R A stop)

theorem Ranked.directions (r : Ranked A B q d R T stop stop') (w : Window A B q d h) (a : A.n = q+d+1) :
    directSites T B (q+d) stop' = (directSites R A q stop).map (· +d) := by
  rw [directSites,directSites,r.physical.positions,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i k
  obtain ⟨t,u⟩ := mem_sites.mp (List.mem_filter.mp k).1
  have v := direct w.slide (by omega : i < q+d+1) u.left q
  rw [push_at] at v
  simp only [Function.comp_apply,v]

theorem Ranked.roots (r : Ranked A B q d R T stop stop') (w : Window A B q d h) (a : A.n = q+d+1)
    (s : Anchors A) (o : A.Ordered) (v : publicRow ≤ h) :
    directHeads T B (q+d) stop' = (directHeads R A q stop).map
      (headMove (positionOf A q) (pathGap B q d).length) := by
  rw [directHeads,directHeads,r.directions w a,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i y
  obtain ⟨u,t⟩ := List.mem_filter.mp y
  obtain ⟨y,z⟩ := List.mem_filter.mp u
  obtain ⟨t0,k⟩ := mem_sites.mp y
  have l : i ≤ q+d := by omega
  have b := (of_decide_eq_true z).1
  obtain ⟨g,m,p⟩ := w.over (of_decide_eq_true t) l
  have name := (s.supplied o b m (public_lt.trans (v.trans_lt p))).2
  have move := r.heads k.left l b
  rw [gapWidth,if_pos name] at move
  exact move

theorem heads_compare {L U : List (PublicHead γ β ν)} (q d : ℕ) :
    L.map (headMove q d) < U.map (headMove q d) ↔ L < U :=
  (list_strict (head_strict _ _)).lt_iff_lt

structure HeadTrial (A B : Table) (q d : ℕ) (R T : Receipts (Packet γ β ν)) (stop stop' : ℕ → ℕ) : Prop where
  fees : Ranked A B q d R T stop stop'
  sites : directSites T B (q+d) stop' = (directSites R A q stop).map (· + d)
  direct : directHeads T B (q+d) stop' = (directHeads R A q stop).map
    (headMove (positionOf A q) (pathGap B q d).length)
  allHeads : (publicSites T B (q+d) stop').map (publicHead T B stop') =
    (publicSites R A q stop).map (fun x => headMove (positionOf A q) (gapWidth A B q d x)
      (publicHead R A stop x))
end
end R5Z.Fee.Pieces
