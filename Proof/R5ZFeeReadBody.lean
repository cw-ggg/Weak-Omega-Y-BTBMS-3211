import R5ZFeeFirstBody
/-! 原表副列的第一次次行查名与 `ychild` 实际采用的名次和 D/S 号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {i j x m f r u v : ℕ} {g h H : Addr} {s : Symbol} {L : List (ℕ × ℕ)}

def rawTag (A : Table) (f m : ℕ) (h : Addr) :=
  (rawRanges A f m h).head?.bind fun z => bodyTag A m z.1 z.2

theorem raw_lt (o : A.Ordered) (k : Issuer A f m h) (t : after A f < limit f m h)
    (b : rawTag A f m h = some i) : i < 2 * positionOf A m := by
  have c := raw_ranges o t
  unfold rawTag at b
  generalize rawRanges A f m h = W at c b
  generalize rawStop A f m h = endAt at c
  cases c with
  | nil => contradiction
  | cons p _ => exact body_tag_lt k t p b

theorem raw_first (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 r) (p : LastPaid A r m H)
    (b : Band A H r g) (t : 0 < g.deg) (u : Quiet A r r ground (initial H r)) :
    rawTag A (r+1) r g = (firstTag A r H).map (rankTag (pathOf A r).idxOf) := by
  have k := t.trans_le (b.le p)
  have c := raw_ranges o ((direct_test p b t).mp u)
  have a : mirror (r+1) r g = sep H r := by rw [mirror,raised_one p b t];rfl
  have eq := firstList_iff s o z p k u
  unfold rawTag firstTag
  generalize rawRanges A (r+1) r g = W at c ⊢
  generalize rawStop A (r+1) r g = endAt at c
  cases c with
  | nil n =>
    have h : ¬ firstRaw A r H := fun y => n ((stricter p k (copy_bound p k u) y.1 y.2.1).trans a.symm)
    rw [not_ne_iff.mp (mt eq.mp h)];rfl
  | @cons _ v _ _ l _ =>
    obtain ⟨c,d⟩ := at_sep (l.starts.trans a)
    change bodyTag A r (r+2) v = _
    rw [bodyTag]
    split
    next y =>
      have j := (range_ground l).mp y.1
      have e : firstList A r H = bodyNames A r (r+2) := by
        simp only [firstList,bodyNames,c,d,j,true_and]
      rw [← e]
      cases i0 : (firstList A r H).getLast? with
      | none => rfl
      | some i =>
        have w := (firstList_last s o z p k u i0).2
        rw [Option.map_some,Option.map_some,Option.map_some,Option.some.injEq,name_drop_last w,rankTag]
        simp only [show (2*i + if A publicRow 2 (r+3) then 1 else 0) / 2 = i by split <;> omega]
        split <;> omega
    next y =>
      have h : ¬ firstRaw A r H := fun w => y ⟨(range_ground l).mpr w.2.2.1,w.2.2.2⟩
      rw [not_ne_iff.mp (mt eq.mp h)];rfl
end
end R5Z.Fee.Pieces
