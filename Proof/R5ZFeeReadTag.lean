import R5ZFeeLeadTable
/-! 对照 §7.1 首片的真实有树判据。只查询一枚主点自己的首片，原始末低位及其余片不参与本名判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {r i j k m x q d : ℕ} {H h g : Addr}
    {γ β ν : Type} {a : Heavy γ β ν} {s : Material γ β ν}

def firstRaw (A : Table) (r : ℕ) (H : Addr) := A ground (r+1) (r+2) ∧
    A (initial H r) r (r+2) ∧ A ground (r+2) (r+3) ∧ A secondRow 2 (r+3)

theorem firstList_iff (a0 : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (u : Quiet A r r ground (initial H r)) :
    firstList A r H ≠ [] ↔ firstRaw A r H := by
  constructor
  · intro v
    obtain ⟨i,k⟩ := List.exists_mem_of_ne_nil _ v
    obtain ⟨l,b,c,d,h,e,y⟩ := (firstList_mem a0 o z p t u).mp k
    have lt := lt_of_not_ge fun a => e.not_ge (u.silent b c d a y)
    have f := (ground_gap p.paid.1 t).trans (start_lt H r)
    have p0 := Table.trans a0.first.bit (Table.trans a0.second.bit z public_lt.le) first_lt.le
    have low := Table.trans (Table.lower c (Loc.of_bit p0) f.le) d
    exact ⟨b,c,d,(on_entry a0 o z low y l lt e).1⟩
  rintro ⟨b,c,d,y⟩
  exact List.ne_nil_of_mem ((firstList_mem a0 o z p t u).mpr ⟨le_rfl,b,c,d,secondRow,first_lt,y⟩)

structure FirstPiece (A : Table) (r : ℕ) (H : Addr) (s : Material γ β ν) : Prop where
  tree : firstRaw A r H ↔ (ofLex s).1 ≠ []
  index : ∀ a V, (ofLex s).1 = a :: V → Pays (col A (r+3)) secondRow (label a / 2)
  kind : ∀ a V, (ofLex s).1 = a :: V → (label a % 2 = 1 ↔ A publicRow 2 (r+3))

theorem FirstPiece.real (k : FirstPiece A r H s) (a0 : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (u : Quiet A r r ground (initial H r)) : FirstTag A r H s := by
  rw [FirstTag,firstTag]
  have y := (firstList_iff a0 o z p t u).trans k.tree
  cases e : (ofLex s).1 with
  | nil =>
    have f := not_ne_iff.mp (mt y.mp (by simp [e]))
    rw [f];rfl
  | cons a V =>
    have f := y.mpr (by rw [e];simp)
    have b := List.getLast?_eq_some_getLast f
    have v := (firstList_last a0 o z p t u b).1
    have l := k.index _ _ e
    have n := le_antisymm (l.2 v.1) (v.2 l.1)
    rw [b,List.head?_cons,Option.map_some,Option.map_some,Option.some.injEq,n]
    have c := k.kind _ _ e
    split
    next y => have := c.mpr y;omega
    next y => have := mt c.mp y;omega

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

theorem Prices.tag_read (k : Prices A plus z) (a0 : Anchors A) (o : A.Ordered) (active : A publicRow 2 r)
    (p : LastPaid A r m H) (s : Band A H r g) (t : 0 < g.deg) (e : LastPaid A (r+1) r g)
    (l : 2 ≤ q) (b : q ≤ r)
    (first : Quiet A r r ground (initial H r) → FirstTag A r H (z (r+1))) :
    Unfilled booked r ((booked).name q) ↔ Quiet A q r ground (initial H r) := by
  have d := k.individual (show Issuer A (r+1) r g from ⟨(s.source p e t).2.1,e,t⟩)
  have v := direct_test p s t
  change (¬ plus (r+1) ∧ bill (z (r+1)) < high q) ↔ _
  rw [quiet_at b]
  by_cases y : Quiet A r r ground (initial H r)
  · have w := (first y).late a0 o active p (t.trans_le (s.le p)) y l
    rw [and_iff_right y,and_iff_right (d.openPrice (v.mp y)).1,← w,← not_le]
    exact not_congr touches
  refine iff_of_false (fun a => ?_) (fun k => y k.1)
  have h := a.2
  rw [d.exceptional (mt v.mpr y) a.1,at_name] at h
  exact h.not_ge (high_mono.monotone b)
end
end R5Z.Fee.Pieces
