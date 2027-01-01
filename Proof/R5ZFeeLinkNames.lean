import R5ZFeeHighTrial
/-! 跨一裸返回后取得的次行旧号在此前底祖先上都已取得。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {r i j k m x q d : ℕ} {H h g : Addr}

theorem Anchors.second_floor (s : Anchors A) (o : A.Ordered) (v : A h i x) (y : ground < h) :
    secondRow ≤ h := by
  by_contra! a
  rcases s.low o v a.le with rfl|rfl
  · exact lt_irrefl _ y
  exact lt_irrefl _ a

theorem Anchors.ground_chain (s : Anchors A) (o : A.Ordered) (b : A secondRow i x)
    (v : A ground j x) (t : i < j) : A secondRow i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_contra n
    obtain ⟨k,h,l,u,p,e⟩ := Table.order v t b n
    have f : ground < h := lt_of_not_ge fun z => e ((Table.branch v u z).mpr p)
    have w : A ground 0 j := Table.source v (by change 0 < j;omega)
    have y := Table.lower p ((Table.localize (g:=ground) p (Nat.zero_le k) f.le).mpr w) f.le
    exact n (Table.trans (ih k u (Table.trans y v) l) p (s.second_floor o p f))

theorem Anchors.ancestor_B (s : Anchors A) (o : A.Ordered) (z : A secondRow 2 r)
    (v : A ground r x) (a : A h i x) (t : 2 ≤ i) (u : i < r) (g : ground < h) :
    A secondRow 2 x ∧ A secondRow i x ∧ A secondRow i r := by
  have f := s.second_floor o a g
  have w : A ground 0 x := Table.root v
  have d := Table.lower a ((Table.localize (g:=ground) a (Nat.zero_le i) g.le).mpr w) g.le
  have e : A secondRow 2 x := by
    rcases t.eq_or_lt with rfl|t
    · exact Table.lower a (Table.dest s.second.bit) f
    have b := s.ground_chain o z ((Table.branch v u le_rfl).mp d) t
    exact Table.trans b a f
  have p : A secondRow 1 x := Table.trans s.second.bit e
  have y := Table.lower a ((Table.localize (g:=secondRow) a (show 1 ≤ i by omega) f).mpr p) f
  exact ⟨e,y,s.ground_chain o y v u⟩

theorem on_entry (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (v : A ground r x) (a : A h i x) (t : 2 ≤ i) (u : i < r) (g : ground < h) :
    A secondRow 2 x ∧ A secondRow i x ∧ i ∈ pathOf A r := by
  have b := Table.lower z (Table.dest s.second.bit) public_lt.le
  obtain ⟨a,b,c⟩ := s.ancestor_B o b v a t u g
  exact ⟨a,b,(s.path_iff o z).mpr ⟨t,c⟩⟩
end
end R5Z.Fee
