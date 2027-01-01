import R5ZFeePrivatePrefix
/-! 星号片在确切表长上保留首低接。两列可以隔开整个真实私段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
local notation "μ" => push q d

theorem slot_copy (s : A.Slide B q d n) (l : x < n) (u : q ≤ r) (k : SlotMax A x r g) :
    SlotMax B (x+d) (r+d) (g.map (μ)) := by
  have t := Table.lt k.bit
  rw [← push_right u (d:=d),← push_right (u.trans t.le) (d:=d)]
  refine ⟨s.carry l k.bit,?_⟩
  intro h y
  obtain ⟨_,_,z,v⟩ := s.back l t (.last s.strict r) y
  exact v.trans ((Addr.strict s.strict).monotone (k.high z))

theorem slot_uncopy (s : A.Slide B q d n) (l : x < n) (u : q ≤ r) (k : SlotMax B (x+d) (r+d) g) :
    ∃ t, SlotMax A x r t ∧ g = t.map (μ) := by
  have low := Table.lt k.bit
  obtain ⟨t,w⟩ := slotMax ((below s l (by omega) r).mp (by rw [push_right u];exact ⟨_,k.bit⟩))
  have y := slot_copy s l u w
  exact ⟨t,w,le_antisymm (y.high k.bit) (k.high y.bit)⟩

theorem low_copy (s : A.Slide B q d n) (l : x < n) (u : q ≤ r) :
    (∃ t, LowLink B (r+d) (x+d) (H.map (μ)) t) ↔ ∃ t, LowLink A r x H t := by
  constructor
  · rintro ⟨t,w⟩
    have lo := w.direct.1.left
    have j := direct s l (by omega) (r+1)
    have b := w.lowest
    rw [Nat.add_right_comm r d 1] at b
    rw [push_right (by omega : q ≤ r+1),Nat.add_right_comm r 1 d] at j
    obtain ⟨a,y,e⟩ := slot_uncopy s l (by omega) b
    obtain ⟨z,v,k⟩ := slot_uncopy s l u w.atRoot
    have eq : H.tip r 0 = z := (shiftMono q d).injective (by rw [Addr.map_tip,push_right u,k])
    subst z
    exact ⟨_,⟨j.mp w.direct,y,(shiftMono q d).lt_iff_lt.mp (e ▸ w.low),v⟩⟩
  rintro ⟨t,w⟩
  have lo := w.direct.1.left
  have j := direct s l (by omega) (r+1)
  have a := slot_copy s l (by omega : q ≤ r+1) w.lowest
  have k := slot_copy s l u w.atRoot
  rw [push_right (by omega : q ≤ r+1),Nat.add_right_comm r 1 d] at j
  rw [Addr.map_tip,push_right u] at k
  rw [Nat.add_right_comm r 1 d] at a
  exact ⟨_,⟨j.mpr w.direct,a,shiftMono q d w.low,k⟩⟩

theorem low_first (s : A.Slide B q d A.n) (e : B.n = A.n+d) (u : q ≤ r) :
    link B (r+d) (H.map (μ)) = (link A r H).map (· + d) := by
  have fromB : ∀ ⦃y g⦄, LowLink B (r+d) y (H.map (μ)) g →
      ∃ x, y=x+d ∧ ∃ t, LowLink A r x H t := by
    intro y g k
    have a := Table.lt k.atRoot.bit
    have b := Table.bound k.atRoot.bit
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ y)
    exact ⟨x,rfl,(low_copy s (by omega) u).mp ⟨_,k⟩⟩
  cases m : link A r H with
  | none =>
    cases n : link B (r+d) (H.map (μ)) with
    | none => rfl
    | some y =>
      obtain ⟨_,k⟩ := (link_iff.mp n).1
      obtain ⟨x,_,t,z⟩ := fromB k
      rw [link,dif_pos (show ∃ a b, LowLink A r a H b from ⟨_,_,z⟩)] at m
      contradiction
  | some x =>
    have w := link_iff.mp m
    obtain ⟨t,k⟩ := w.1
    refine link_iff.mpr ⟨(low_copy s (Table.bound k.atRoot.bit) u).mpr ⟨_,k⟩,?_⟩
    intro y g z
    obtain ⟨i,rfl,_,a⟩ := fromB z
    exact Nat.add_le_add_right (w.2 a) d

theorem back_move (p : Pricing A B q d h R T f read) (k : q < r)
    (ih : ∀ x, r < x → x ≤ q+d → Inputs A B q d x h R T f read) (H : Addr) :
    back T B (r+d) (H.map (μ)) = (back R A r H).map (shift q d f) := by
  have w := p.copy.slide
  have e : B.n = A.n+d := by rw [p.width,p.width'];omega
  rw [← p.width] at w
  rw [back,low_first w e k.le,back]
  cases l : link A r H with
  | none => rfl
  | some x =>
    obtain ⟨_,z⟩ := (link_iff.mp l).1
    have y := Table.lt z.atRoot.bit
    have a := Table.bound z.atRoot.bit
    rw [p.width] at a
    have u := p.copy.point p.width p.width' (k.trans y) (Nat.lt_succ_iff.mp a)
    exact after_shift H (ih x y (Nat.lt_succ_iff.mp a)) p.localFee.rename p.copy u
      (Nat.lt_succ_iff.mp a) p.accept p.order
end
end R5Z.Fee
