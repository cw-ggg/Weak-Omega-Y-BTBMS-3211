import R5ZFeeTier
/-! 把首次严格早差、真列相等后的末高转交统一用于紧后列及越过私段的低接列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A B : Table} {g H h K : Addr}
  {m q r d x j i n : ℕ} {R : Receipts α} {X Y : List ℕ}

/-- 单边账面规格。只在实际可能的转交位置要求计费，X 处只用单列条件。 -/
structure Accounts (R : Receipts α) (A : Table) (q d j : ℕ) : Prop where
  accepted : R.Accepted A
  siblings : R.Siblings A
  pos : ∀ i, ⊥ < R.packet i
  shape : ∀ ⦃x i H⦄, q < x → x ≤ j+d → i < q → LastPaid A x i H → 0 < H.deg →
    (R.atRow x H).valid (R.name x) H.deg
  rows : ∀ ⦃r m H⦄, Entry A q d j r m H → 0 < H.deg →
    R.Register A r H ∧ R.Register A (r+d) H

def Compared (R : Receipts α) (q d r m : ℕ) (H : Addr) :=
  R.read r m H (R.name q) ≤ R.read (r+d) m H (R.name (q+d))

def Later (R : Receipts α) (A : Table) (q d j r : ℕ) (H : Addr) :=
  ∀ ⦃x n K⦄, r < x → H ≤ K → Entry A q d j x n K → 0 < K.deg → Compared R q d x n K

/-- `x` 为真正开始转交的那一列，允许在私段后才转出。 -/
structure Position (A : Table) (q d j r x : ℕ) (H : Addr) : Prop where
  advance : r < x
  time : x ≤ j
  before : Ceiling A q x H
  after : Ceiling A q (x+d) H

theorem Accounts.valid (c : Accounts R A q d j) (l : q < x) (u : x ≤ j+d)
    (e : Ceiling A q x H) : R.ValidAt A x (H ≤ ·) :=
  fun ⦃_ _⦄ p t => c.shape l u (e.high p.paid.1 t) p

theorem Position.transfer (z : Position A q d j r x H)
    (f : First A q d j) (o : A.Ordered) (start : A g q (q+d)) (p : Entry A q d j r m H)
    (c : Accounts R A q d j) (ih : Later R A q d j r H)
    (u : OY.Trace (col A x) x (H ≤ ·) X) (v : OY.Trace (col A (x+d)) (x+d) (H ≤ ·) Y)
    (t : X < Y ∨ X = Y ∧ x < j) :
    cutTail (R.name q) (R.paid A x (H ≤ ·) X) ≤
      cutTail (R.name (q+d)) (R.paid A (x+d) (H ≤ ·) Y) := by
  have k := p.fromQ.trans_lt z.advance
  have l := z.time
  obtain ⟨b,b'⟩ := lives f o start k l
  have low := trace_limit u (fun ⦃_ _⦄ t h => z.before.high h t)
  have low' := trace_limit v (fun ⦃_ _⦄ t h => z.after.high h t)
  have upper : ∀ ⦃h a : Addr⦄, H ≤ h → h ≤ a → H ≤ a := fun ⦃_ _⦄ e y => e.trans y
  rcases t with t|⟨rfl,t⟩
  · exact (Receipts.strict_turn c.accepted c.siblings (c.valid k (by omega) z.before)
      (c.valid (by omega) (by omega) z.after) b b' u v low low' upper t _).le
  by_cases nil : X = []
  · subst X; exact le_rfl
  obtain ⟨b1,b2⟩ := live_next f o start k t
  obtain ⟨i,h,l1,y⟩ := not_not.mp (mt (trace_empty u).mpr nil)
  obtain ⟨n,K,a,l2⟩ := lastPaid y
  have hK := l1.trans l2
  obtain ⟨_,w⟩ := f.forecast
  have next := w.matching k.le t a (z.before.high a.paid.1 hK)
    (fun ⦃_ _⦄ s h => (p.bound s h).trans_le hK)
  exact Receipts.pass c.accepted b b' b1 b2 u v nil low upper a _ (by omega)
    (ih z.advance hK next)

theorem turn_rise (w : Forecast A B q d j) (p : Entry A q d j r m H)
    (l : H.tip r 0 ≤ g) (v : g < H) :
    H.tip (r+d) 0 ≤ g.map (OneY.Normalization.push q d) ∧
      g.map (OneY.Normalization.push q d) < H := by
  have a := early_map (d:=d) p.left.paid.1 p.old
  have u := (Addr.strict w.matchAll.strict).monotone l
  rw [Addr.map_tip,a,push_right p.fromQ] at u
  exact ⟨u,(Addr.strict w.matchAll.strict v).trans_eq a⟩

/-- 在原生转交处无需再给定共同前额、前额早名或新行实付条件。 -/
theorem Accounts.direct (c : Accounts R A q d j)
    (f : First A q d j) (o : A.Ordered) (start : A h q (q+d)) (p : Entry A q d j r m H)
    (t : 0 < H.deg) (ih : Later R A q d j r H) (l : H.tip r 0 ≤ g) (v : g < H)
    (s : SlotMax A (r+1) r g)
    (s' : SlotMax A (r+1+d) (r+d) (g.map (OneY.Normalization.push q d)))
    (u : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X)
    (y : OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y)
    (e : X < Y ∨ X = Y ∧ r+1 < j) (nz : Y ≠ []) : Compared R q d r m H := by
  obtain ⟨a,b⟩ := c.rows p t
  obtain ⟨_,w⟩ := f.forecast
  obtain ⟨l',v'⟩ := turn_rise w p l v
  obtain ⟨c1,c2,_⟩ := w.same_slot p.fromQ p.before p.left.paid p.old p.bound s l v s'
  have z : Position A q d j r (r+1) H := ⟨Nat.lt_succ_self _,p.before,c1,c2⟩
  have n := z.transfer f o start p c ih u y e
  have b1 := R.mono.monotone p.fromQ
  have b2 := R.mono.monotone (Nat.add_le_add_right p.fromQ d)
  rw [show r+1+d = r+d+1 by omega] at s' y n
  rw [Compared,b.turned p.right (.mid s' l' v') v' y nz (R.pos _) b2,Addr.deg_map]
  by_cases ex : X = []
  · subst X
    exact (a.ended_le p.left (.mid s l v) (no_out p.left s l v u) (R.pos _) b1).trans
      (List.cons_le_cons _ (nilLe _))
  rw [a.turned p.left (.mid s l v) v u ex (R.pos _) b1]
  exact List.cons_le_cons _ n

end
end R5Z.Fee
