import R5ZFeeKeep
import R5ZFeeStarMove
/-! 未满后的首次低接。真实源列在首差以前的全部候选与目标候选一一对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
variable {A B : Table} {H h g t : Addr} {r m q j d x i : ℕ}

theorem recover_max (w : Forecast A B q d j) (l : q ≤ i) (k : x < j)
    (s : SlotMax A (x+d) (i+d) g) :
    ∃ h, SlotMax A x i h ∧ h.map (push q d) = g := by
  have e := Table.lt s.bit
  have f := w.old k
  have b := (FeeStar.below f (Nat.lt_succ_self x) (by omega) i).mp
    (by rw [push_right l];exact ⟨_,s.bit⟩)
  obtain ⟨h,v⟩ := slotMax b
  have p := shift_slot w v l k.le
  have u := Nat.add_lt_add_right k d
  exact ⟨h,v,le_antisymm (s.high ((w.pre u).mp p.bit)) (p.high ((w.pre u).mpr s.bit))⟩

theorem recover_low (w : Forecast A B q d j) (p : Entry A q d j r m H) (k : x < j)
    (s : LowLink A (r+d) (x+d) H g) : ∃ h, LowLink A r x H h ∧ h.map (push q d) = g := by
  have e := s.direct.1.left
  have l := p.fromQ
  have v := s.lowest
  rw [show r+d+1=r+1+d by omega] at v
  obtain ⟨h,b,u⟩ := recover_max w (l.trans (Nat.le_succ _)) k v
  obtain ⟨y,t,a⟩ := recover_max w l k s.atRoot
  have eq := early_map (d:=d) p.left.paid.1 p.old
  have y' : y = H.tip r 0 := (Addr.strict w.matchAll.strict).injective
    (by rw [a,Addr.map_tip,eq,push_right l])
  subst y
  refine ⟨h,⟨?_,b,?_,t⟩,u⟩
  · exact (FeeStar.direct (w.old k) (Nat.lt_succ_self x) (by omega) (r+1)).mp
      (by rw [push_right (by omega : q ≤ r+1),show r+1+d=r+d+1 by omega];exact s.direct)
  exact (Addr.strict w.matchAll.strict).lt_iff_lt.mp (by rw [u,eq];exact s.low)

/-- 右方只需核定该列没有重新进入较晚的树，且两个根都未上升。 -/
structure LowExit (A : Table) (r x : ℕ) (H t : Addr) : Prop where
  left : ∀ ⦃i h⦄, A h i x → i ≤ r+1
  first : ∀ ⦃h⦄, A h (r+1) x → h ≤ t
  second : ∀ ⦃h⦄, A h r x → h ≤ H.tip r 0

theorem LowLink.move (w : Forecast A B q d j) (p : Entry A q d j r m H) (k : x ≤ j)
    (s : LowLink A r x H h) (b : LowExit A (r+d) (x+d) H (h.map (push q d))) :
    LowLink A (r+d) (x+d) H (h.map (push q d)) := by
  have u := p.fromQ
  have f := shift_slot w s.lowest (u.trans (Nat.le_succ _)) k
  rw [show r+1+d=r+d+1 by omega] at f
  have e := early_map (d:=d) p.left.paid.1 p.old
  have v := shift_slot w s.atRoot u k
  rw [Addr.map_tip,e,push_right u] at v
  have z : SlotMax A (x+d) (r+d+1) (h.map (push q d)) := by
    refine ⟨?_,b.first⟩
    by_contra n
    obtain ⟨_,_,a,_,t,_⟩ := w.through k (Table.lt f.bit) f.bit n
    exact a.not_ge (b.left t)
  refine ⟨⟨⟨_,z.bit⟩,fun ⦃_⦄ y => b.left y.choose_spec⟩,z,
    (Addr.strict w.matchAll.strict s.low).trans_eq e,⟨?_,b.second⟩⟩
  by_contra n
  obtain ⟨i,a,l,_,t,y⟩ := w.through k (Table.lt v.bit) v.bit n
  have rfl' := le_antisymm (b.left t) l
  subst i
  exact y (Table.lower f.bit ((w.pre.loc ((Table.lt t).trans_le (Nat.add_le_add_right k d))).mpr (Table.loc t)) (b.first t))

theorem link_move (w : Forecast A B q d j) (p : Entry A q d j r m H) (k : x ≤ j)
    (y : link A r H = some x) (v : LowLink A (r+d) (x+d) H t) :
    link A (r+d) H = some (x+d) := by
  refine link_iff.mpr ⟨⟨_,v⟩,?_⟩
  intro i a b
  by_contra! l
  have e := b.direct.1.left
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  obtain ⟨h,s,_⟩ := recover_low w p (by omega : z < j) b
  exact l.not_ge (Nat.add_le_add_right ((link_iff.mp y).2 s) d)

/-- 只在右方确实是首败格时才需核定末两格上界。 -/
theorem LowLink.earlier (w : Forecast A B q d j) (p : Entry A q d j r m H) (k : x < j)
    (s : LowLink A r x H h) : LowExit A (r+d) (x+d) H (h.map (push q d)) := by
  have u := p.fromQ
  have b := s.direct.1.left
  have g := (FeeStar.direct (w.old k) (Nat.lt_succ_self x) (by omega) (r+1)).mpr s.direct
  rw [push_right (by omega : q ≤ r+1),show r+1+d=r+d+1 by omega] at g
  have f := shift_slot w s.lowest (u.trans (Nat.le_succ _)) k.le
  rw [show r+1+d=r+d+1 by omega] at f
  have y := shift_slot w s.atRoot u k.le
  rw [Addr.map_tip,early_map p.left.paid.1 p.old,push_right u] at y
  exact ⟨fun ⦃_ _⦄ t => g.2 ⟨_,t⟩,fun ⦃_⦄ t => f.high ((w.pre (Nat.add_lt_add_right k d)).mpr t),
    fun ⦃_⦄ t => y.high ((w.pre (Nat.add_lt_add_right k d)).mpr t)⟩
end R5Z.Fee
