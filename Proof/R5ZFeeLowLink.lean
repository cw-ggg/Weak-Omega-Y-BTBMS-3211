import R5ZFeePieces
/-! 私片之后的第一低接可跨越任意多列。比较在同一实际 X 以前的旧格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Fee
open OY
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Failure
variable {A B : Table} {g H h K : Addr} {m q r d x j i n : ℕ} {X Y : List ℕ}

/-- 两次低接。t 是对刚经过的主点所付的最低要求。 -/
structure LowLink (A : Table) (r x : ℕ) (H t : Addr) : Prop where
  direct : Direct A (r+1) x
  lowest : SlotMax A x (r+1) t
  low : t < H
  atRoot : SlotMax A x r (H.tip r 0)

theorem LowLink.ceiling (s : LowLink A r x H h) (p : LastPaid A r m H) (v : m < q) :
    Ceiling A q x H := by
  have k := ceiling_of_paid p.paid v
  intro i g u y
  rcases lt_trichotomy i r with e|rfl|e
  · exact k u ((k.freeze s.atRoot.bit le_rfl u e _).mp y)
  · exact (s.atRoot.high y).trans_lt (Addr.tip_lt _ _ _)
  have eq := le_antisymm (s.direct.2 ⟨_,y⟩) e
  rw [eq] at y
  exact (s.lowest.high y).trans_lt s.low

theorem shift_slot (w : Forecast A B q d j) (s : SlotMax A x r g) (l : q ≤ r) (k : x ≤ j) :
    SlotMax B (x+d) (r+d) (g.map (push q d)) := by
  have u := Table.lt s.bit
  have t := Nat.lt_succ_of_le k
  have b := w.matchAll
  rw [← push_right l (d:=d),← push_right (l.trans u.le) (d:=d)]
  refine ⟨b.carry t s.bit,?_⟩
  intro h y
  obtain ⟨_,_,a,f⟩ := b.back t u (.last b.strict r) y
  exact f.trans ((Addr.strict b.strict).monotone (s.high a))

theorem LowLink.late (s : LowLink A r x H h) (w : Forecast A B q d j)
    (p : Entry A q d j r m H) (k : x ≤ j) (b : LowLink A (r+d) (x+d) H (h.map (push q d))) :
    ∀ i, q ≤ i → i < x+d → SameDemand B A i (x+d) := by
  have a := shift_slot w s.atRoot p.fromQ k
  rw [Addr.map_tip,early_map p.left.paid.1 p.old,push_right p.fromQ] at a
  have eq := b.atRoot.same a (w.pre.restrict (by omega)).symm
  intro i u l
  rcases lt_trichotomy i (r+d) with lt|rfl|lt
  · exact freeze_both (ceiling_of_paid p.right.paid p.old) (w.pre.restrict (by omega))
      (Table.lt b.atRoot.bit) b.atRoot.bit le_rfl eq u lt
  · exact fun g => (eq g).symm
  rcases lt_or_eq_of_le (show r+d+1 ≤ i from lt) with g|g
  · have earlier := p.fromQ
    have t := w.matchAll
    obtain ⟨i',rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
    have f : q ≤ i' := by omega
    have j' : i' < x := by omega
    intro y
    constructor
    · intro z
      rw [← push_right f (d:=d),← push_right (f.trans j'.le) (d:=d)] at z
      obtain ⟨_,_,v,_⟩ := t.back (Nat.lt_succ_of_le k) j' (.last t.strict i') z
      have v' := s.direct.2 ⟨_,v⟩
      omega
    exact fun t => (g.not_ge (b.direct.2 ⟨_,t⟩)).elim
  subst i
  have y := shift_slot w s.lowest (p.fromQ.trans (Nat.le_succ _)) k
  rw [show r+1+d = r+d+1 by omega] at y
  exact y.same b.lowest (w.pre.restrict (by omega))

theorem LowLink.lower (s : LowLink A r x H h) (w : Forecast A B q d j)
    (p : Entry A q d j r m H) (b : LowLink A (r+d) (x+d) H (h.map (push q d)))
    (t : i < q) (v : A g i (x+d)) (e : g < H) : A g i x := by
  have y := t.trans_le p.fromQ
  have z := (Table.size v).trans y
  have a := (Table.branch b.atRoot.bit (by omega : i < r+d)
    (Addr.lt_tip (Table.valid v) (z.trans (Nat.le_add_right _ _)) e 0).le).mp v
  exact (Table.branch s.atRoot.bit y (Addr.lt_tip (Table.valid v) z e 0).le).mpr
    ((w.early_eq p.before p.fromQ t).mp a)

/-- 低接后，筛上字相等就必未到 X，允许在下一对真实位置继续。 -/
theorem LowLink.traces (s : LowLink A r x H h) (w : Forecast A B q d j)
    (p : Entry A q d j r m H) (k : x ≤ j) (b : LowLink A (r+d) (x+d) H (h.map (push q d))) :
    ∃ X Y, Trace (col A x) x (H ≤ ·) X ∧ Trace (col A (x+d)) (x+d) (H ≤ ·) Y ∧
      (X < Y ∨ X = Y ∧ x < j) := by
  have l := p.fromQ.trans_lt (Table.lt s.atRoot.bit)
  have fixed := s.late w p k b
  have a : Agree (col B (x+d)) (col A x) q := fun ⦃_ _⦄ v =>
    w.matchAll.late (Nat.lt_succ_of_le k) l.le v
  have d0 := a.symm.dom.trans (Early.dom (w.through k) fixed (by omega))
  have d1 : Dom (screen (H ≤ ·) (col A x)) (screen (H ≤ ·) (col A (x+d))) q := by
    rintro i g t ⟨u,e⟩ z
    obtain ⟨i',g',r,t',v,n⟩ := d0 t e (fun u' => z ⟨u,u'⟩)
    exact ⟨_,_,r,t',⟨le_of_not_gt (fun y => n (s.lower w p b t' v y)),v⟩,fun f => n f.2⟩
  obtain ⟨X,v⟩ := trace_exists (A.fits x) (H ≤ ·) q
  obtain ⟨Y,y⟩ := trace_exists (A.fits (x+d)) (H ≤ ·) q
  refine ⟨X,Y,v.widen l.le (fun ⦃_ _⦄ e u => (s.ceiling p.left p.old).high u e),
    y.widen (by omega) (fun ⦃_ _⦄ e u => (b.ceiling p.right p.old).high u e),?_⟩
  rcases ((trace_order (A.fits _) (A.fits _) v y).mp d1).eq_or_lt with eq|lt
  · right;refine ⟨eq,k.lt_of_ne ?_⟩
    intro ex;subst x
    have rev := (trace_order (A.fits _) (A.fits _) y v).mpr eq.ge
    apply w.strict.2
    have same : Agree (col A j) (col A (j+d)) q := by
      by_contra bad
      obtain ⟨i,g,u,z,n,e⟩ := (show Earlier (col A j) (col A (j+d)) q from ⟨d0,bad⟩).witness
      have h0 : H ≤ g := le_of_not_gt fun lt => n (s.lower w p b u z lt)
      obtain ⟨j',g',i1,i2,z',n'⟩ := rev u ⟨h0,z⟩ (fun v => n v.2)
      exact n' ⟨z'.1,(e j' i1 i2 g').mp z'.2⟩
    intro g i k
    rcases lt_or_ge i q with t|t
    · exact (a t).trans (same t)
    exact fixed _ t k g
  exact .inl lt

end R5Z.Fee
