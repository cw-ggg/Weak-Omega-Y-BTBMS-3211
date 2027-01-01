import R5ZRealTrace
/-! 原生早父转交。每一步从整表上再取最大实行与最晚供应父。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {H g h K : Addr} {q r i j d f m n : ℕ}

structure LastPaid (A : Table) (r m : ℕ) (H : Addr) : Prop where
  paid : OY.Pays (col A r) H m
  high : ∀ ⦃i g⦄, A g i r → g ≤ H

theorem lastPaid (b : A g i r) : ∃ m H, LastPaid A r m H ∧ g ≤ H := by
  obtain ⟨H,⟨k,p⟩,z⟩ := max_on (A.fits r).finite ⟨g,i,b⟩
  obtain ⟨m,_,v,e⟩ := last_on (P := fun x => A H x r) ⟨k,Table.lt p,p⟩
  exact ⟨m,H,⟨⟨v,fun ⦃_⦄ t => e _ (Table.lt t) t⟩,fun ⦃_ _⦄ t => z _ ⟨_,t⟩⟩,z g ⟨i,b⟩⟩

theorem LastPaid.unique (p : LastPaid A r m H) (v : LastPaid A r n K) : m = n ∧ H = K := by
  have e := le_antisymm (v.high p.paid.1) (p.high v.paid.1)
  subst K
  exact ⟨le_antisymm (v.paid.2 p.paid.1) (p.paid.2 v.paid.1),rfl⟩

/-- 同时约束两份入口的关键量。比较时始终在原生完整表上取值。 -/
structure Entry (A : Table) (q d j r m : ℕ) (H : Addr) : Prop where
  fromQ : q ≤ r
  before : r < j
  old : m < q
  bound : Ceiling A q (q+d) H
  left : LastPaid A r m H
  right : LastPaid A (r+d) m H

namespace Forecast
variable (w : Forecast A B q d j)
include w

theorem matching (u : q ≤ r) (t : r < j) (p : LastPaid A r m H)
    (l : m < q) (a : Ceiling A q (q+d) H) : Entry A q d j r m H := by
  have b := w.early_paid t u p.paid l a
  refine ⟨u,t,l,a,p,b,?_⟩
  intro i g v
  rcases lt_or_ge i q with h|h
  · exact p.high ((w.early_eq t u h).mp v)
  exact (ceiling_of_paid b l h v).le

theorem next_entry (p : Entry A q d j r m H) (t : r+1 < j)
    (s : SlotMax A (r+1) r g) (l : H.tip r 0 ≤ g) (v : g < H)
    (transfer : ∃ i h, H ≤ h ∧ A h i (r+1)) :
    ∃ n K, H ≤ K ∧ Entry A q d j (r+1) n K := by
  obtain ⟨i,h,b,y⟩ := transfer
  obtain ⟨n,K,k,z⟩ := lastPaid y
  have a := b.trans z
  have c := (ceiling_of_paid p.left.paid p.old).next s l v
  exact ⟨n,K,a,w.matching (p.fromQ.trans (Nat.le_succ _)) t k (c.high k.paid.1 a)
    (fun ⦃_ _⦄ b e => (p.bound b e).trans_le a)⟩

end Forecast

theorem First.entry (w : First A q d j) (o : A.Ordered) (p : LastPaid A q m H)
    (e : ¬ A H q (q+d)) : Entry A q d j q m H := by
  obtain ⟨B,u⟩ := w.forecast
  have l := Table.lt p.paid.1
  exact u.matching le_rfl w.over.start p l (fun ⦃_ _⦄ a b =>
    (w.last o).gap o (Table.dest p.paid.1) e a b)

namespace Entry
variable (p : Entry A q d j r m H)
include p

theorem keep (l : q < r) (b : A h q r) (s : SlotMax A (r+1) r g) (y : H.tip r 0 ≤ g) :
    A h q (r+1) :=
  ((ceiling_of_paid p.left.paid p.old).freeze s.bit y le_rfl l h).mpr b

end Entry

/-- 实父字的空性恰好检测这一步有无向早格转交。 -/
theorem trace_empty {X : List ℕ} (x : OY.Trace (col A r) r (H ≤ ·) X) :
    X = [] ↔ ¬ ∃ i h, H ≤ h ∧ A h i r := by
  cases x with
  | nil z => exact ⟨fun _ ⟨_,_,l,y⟩ => z (Table.lt y) l y,fun _ => rfl⟩
  | @cons _ i h _ p _ =>
    exact ⟨fun t => by contradiction,fun t => (t ⟨i,h,p.allow,p.bit⟩).elim⟩

/-- 反向比较时所需的五种末端。下档、提档及转往私料均不再沿本条链递入。 -/
inductive EndAt (A : Table) (q d j r : ℕ) (H : Addr) : Prop where
  | low (e : ∀ ⦃g⦄, A g r (r+1) → g < H.tip r 0) : EndAt A q d j r H
  | full (g : Addr) (t : H ≤ g) (b : A g r (r+1))
      (y : A (g.map (push q d)) (r+d) (r+1+d)) : EndAt A q d j r H
  | higher (g h : Addr) (l : H.tip r 0 ≤ g) (v : g < H) (s : SlotMax A (r+1) r g)
      (s' : SlotMax A (r+1+d) (r+d) h) (e : g.map (push q d) < h)
      (j' : r+1 = j) : EndAt A q d j r H
  | strict (g : Addr) (l : H.tip r 0 ≤ g) (v : g < H) (s : SlotMax A (r+1) r g)
      (s' : SlotMax A (r+1+d) (r+d) (g.map (push q d)))
      (X Y : List ℕ) (a : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X)
      (b : OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y)
      (e : X < Y) (j' : r+1 = j) : EndAt A q d j r H
  | no_turn (g : Addr) (l : H.tip r 0 ≤ g) (v : g < H) (s : SlotMax A (r+1) r g)
      (s' : SlotMax A (r+1+d) (r+d) (g.map (push q d)))
      (a : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) [])
      (b : OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) [])
      (j' : r+1 < j) : EndAt A q d j r H

/-- 非空逐行付款父字完全相等时，自下一列的真实最高行重新开始。 -/
inductive Trail (A : Table) (q d j : ℕ) : ℕ → ℕ → Addr → Prop where
  | stop {r m : ℕ} {H : Addr} (p : Entry A q d j r m H) (z : EndAt A q d j r H) : Trail A q d j r m H
  | pass {r m : ℕ} {H g : Addr} {n : ℕ} {K : Addr} (p : Entry A q d j r m H) (l : H.tip r 0 ≤ g) (v : g < H)
      (s : SlotMax A (r+1) r g) (s' : SlotMax A (r+1+d) (r+d) (g.map (push q d)))
      (X : List ℕ) (nz : X ≠ []) (a : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X)
      (b : OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) X)
      (rise : H ≤ K) (t : Trail A q d j (r+1) n K) : Trail A q d j r m H

theorem Forecast.trail (w : Forecast A B q d j) (p : Entry A q d j r m H) :
    Trail A q d j r m H := by
  suffices ∀ N, j ≤ r+N → Trail A q d j r m H from this j (by omega)
  intro N
  induction N generalizing r m H with
  | zero => have := p.before;omega
  | succ N ih =>
    intro cap
    by_cases y : ∀ ⦃g⦄, A g r (r+1) → g < H.tip r 0
    · exact .stop p (.low y)
    push Not at y
    obtain ⟨h,e,y⟩ := y
    obtain ⟨g,s⟩ := slotMax (show A.BelowCol r (r+1) from ⟨_,e⟩)
    have l := y.trans (s.high e)
    rcases lt_or_ge g H with v|v
    · rcases w.real_trace p.fromQ p.before p.left.paid p.old p.bound s l v with
        ⟨z,h,a,b⟩|⟨s',X,Y,a,b,k⟩
      · exact .stop p (.higher g h l v s a b z)
      rcases k with ⟨t,rfl⟩|⟨t,le⟩
      · by_cases eq : X = []
        · subst X;exact .stop p (.no_turn g l v s s' a b t)
        have y := not_not.mp (mt (trace_empty a).mpr eq)
        obtain ⟨n,K,u,q'⟩ := w.next_entry p t s l v y
        exact .pass p l v s s' X eq a b u (ih q' (by omega))
      exact .stop p (.strict g l v s s' X Y a b le t)
    exact .stop p (.full g v s.bit (w.next p.before p.fromQ s.bit))

theorem First.trail (w : First A q d j) (o : A.Ordered) (p : LastPaid A q m H)
    (e : ¬ A H q (q+d)) : Trail A q d j q m H := by
  obtain ⟨_,f⟩ := w.forecast
  exact f.trail (w.entry o p e)

end R5Z.Failure
