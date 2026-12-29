import R5HighEventsCuts
import R5WDescentPath

/-! 以模型内部最小未付位置为游标。纯空阶段只需其前缀封闭性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighEvents
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock HeadClock.OldDef R5WDescent R5HighPay BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {Key Size : Type}

structure Tariff (G : Grid K n B) where
  len : Obj B → Num B.V
  cost : Obj B → Num B.V → Fee K n B

namespace Tariff
variable (L : Tariff G) {F : G.E → Fibre B.H Key Size} {c : Carrier F}

def Stops (e : G.E) (x : Obj B) (j : Num B.V) : Prop :=
  letI := numOrder B.H
  ¬(j < L.len x ∧ G.bill (L.cost x j) ≤ e.val)

def First (e : G.E) (x : Obj B) (j : Num B.V) : Prop :=
  letI := numOrder B.H
  L.Stops e x j ∧ ∀ i, i < j → ¬ L.Stops e x i

open Classical in
def point (e : G.E) (x : Obj B) :=
  if h : ∃ i, L.First e x i then h.choose else L.len x

structure Laws (c : Carrier F) : Prop where
  read : ∀ e x, (F e).member x → Def B.V {nat} (L.Stops e x)
  blank : letI := numOrder B.H
    ∀ e x, (F e).member x → ∀ j, j < L.len x → ∀ i, L.cost x j = toLex (.inl i) →
      i = j ∧ ∀ t, t < j → L.cost x t = toLex (.inl t)
  high : letI := numOrder B.H
    ∀ x, c.chosen G.mid x → ∀ i, i < L.len x → ∀ p, L.cost x i = toLex (.inr p) → G.live p
  increasing : letI := numOrder B.H
    ∀ x, c.chosen G.mid x → StrictMonoOn (L.cost x) (Set.Iio (L.len x))
  same : ∀ g t, g ≤ t → ∀ r, (F t).member r → L.point g r = L.point t r →
    (F g).name r = (F t).name r ∧ (F g).key r = (F t).key r
  empty : ∀ x, (F G.last).member x → L.point G.last x = L.len x → (F G.last).name x = ⊥

namespace Laws
variable {L} (w : L.Laws c) {e : G.E} {x : Obj B}
include w

theorem first (h : (F e).member x) : L.First e x (L.point e x) := by
  letI := numOrder B.H
  have a : ∃ i, L.First e x i := leastNum B.H (w.read e x h) ⟨L.len x,fun u => lt_irrefl _ u.1⟩
  rw [point,dif_pos a]
  exact a.choose_spec

theorem bound (h : (F e).member x) : letI := numOrder B.H; L.point e x ≤ L.len x := by
  letI := numOrder B.H
  exact le_of_not_gt fun l => (w.first h).2 _ l fun u => lt_irrefl _ u.1

theorem prior {i : Num B.V} (h : (F e).member x) : letI := numOrder B.H
    i < L.len x → G.bill (L.cost x i) ≤ e.val →
    (L.cost x i = Grid.free K n B ∨ G.active (L.cost x i)) ∧
      ∀ j, j < i → L.cost x j < L.cost x i := by
  letI := numOrder B.H
  intro l t
  generalize eq : L.cost x i = q at t ⊢
  obtain ⟨j|p,rfl⟩ := toLex.surjective q
  · obtain ⟨rfl,prev⟩ := w.blank e x h i l j eq
    constructor
    · by_cases a : j = (BareNumbers.numbers B.H).zero
      · exact .inl (by rw [a]; rfl)
      exact .inr a
    intro u b
    rw [prev _ b]
    exact Sum.Lex.inl_lt_inl_iff.mpr b
  have ne : (toLex (.inr p) : Fee K n B) ≠ Grid.free K n B :=
    fun a => Sum.inr_ne_inl (toLex.injective a)
  rw [Grid.bill,if_neg ne] at t
  have m := c.earlier e x h G.mid ((G.high_gt p true).trans_le t)
  refine ⟨.inr (w.high x m i l p eq),fun j b => ?_⟩
  rw [← eq]
  exact w.increasing x m (b.trans l) l b

theorem point_iff (h : (F e).member x) (i : Num B.V) : letI := numOrder B.H
    i < L.point e x ↔ i < L.len x ∧ G.bill (L.cost x i) ≤ e.val := by
  letI := numOrder B.H
  refine ⟨fun u => not_not.mp ((w.first h).2 i u),?_⟩
  rintro ⟨l,t⟩
  apply lt_of_not_ge
  intro bad
  apply (w.first h).1
  refine ⟨bad.trans_lt l,?_⟩
  rcases bad.eq_or_lt with a|a
  · rw [a]; exact t
  exact (G.bill_strict ((w.prior h l t).2 _ a)).le.trans t

omit w in
include c in
theorem step {u : G.E} (h : (F e).member x) (ue : u ≤ e) : (F u).member x := by
  rcases ue.eq_or_lt with rfl|l
  · exact h
  exact c.subset _ _ (c.earlier _ _ h _ l)

theorem mono (x : Obj B) (u e : G.E) (ue : u ≤ e) (h : (F e).member x) :
    letI := numOrder B.H; L.point u x ≤ L.point e x := by
  letI := numOrder B.H
  apply le_of_not_gt
  intro b
  obtain ⟨l,t⟩ := (w.point_iff (step (c:=c) h ue) _).mp b
  exact (w.first h).1 ⟨l,t.trans ue⟩

theorem hit (e : G.E) (ne : Nonempty (Set.Iio e))
    (many : ∀ g, g < e → ∃ u, g < u ∧ u < e) (x : Obj B) (h : (F e).member x) :
    letI := numOrder B.H; ∀ j, j < L.point e x → ∃ g, g < e ∧ j < L.point g x := by
  letI := numOrder B.H
  intro j a
  obtain ⟨l,t⟩ := (w.point_iff h j).mp a
  rcases (w.prior h l t).1 with r|r
  · obtain ⟨g⟩ := ne
    refine ⟨g.val,g.property,(w.point_iff (step (c:=c) h g.property.le) j).mpr ⟨l,?_⟩⟩
    rw [r,G.bill_free]
    exact (G.bounds _).1
  rw [G.bill_active r] at t
  have u : G.cut r true < e := by
    rcases (show G.cut r true ≤ e from t).eq_or_lt with eq|lt
    · subst e
      obtain ⟨g,lt,gt⟩ := many _ (G.adjacent r).1
      exact ((G.adjacent r).2 g gt |>.not_gt lt).elim
    exact lt
  exact ⟨_,u,(w.point_iff (step (c:=c) h u.le) j).mpr ⟨l,(G.bill_active r).le⟩⟩

def cursors : Cursors B.H F := ⟨L.point,w.mono,w.hit,w.same⟩

def rows : Rows c w.cursors G.first G.mid G.last L.len (n+1) K where
  before := G.before
  after := G.after
  top e := (G.bounds e).2
  cost := L.cost
  right e q := G.bill q = e.val
  one := G.bill_free
  blank i t := by
    have a : G.active (toLex (.inl i)) := t
    exact ⟨G.cut a true,G.blank_lt i true,G.bill_active a⟩
  physical := by
    letI := numOrder B.H
    intro x sel i l j e
    exact (w.blank _ _ (c.subset _ _ sel) i l j e).1
  high := by
    letI := numOrder B.H
    intro x sel i l p e
    have a : G.active (toLex (.inr p)) := w.high _ sel i l p e
    exact ⟨G.cut a true,G.high_gt p true,(G.slot_bounds (toLex (.inr p)) true).2.1,G.bill_active a⟩
  increasing := w.increasing
  stop := by
    letI := numOrder B.H
    intro e q b x _ h l
    apply G.bill_strict.lt_iff_lt.mp
    rw [b]
    exact lt_of_not_ge fun t => (w.first h).1 ⟨l,t⟩
  bound := fun _ h => w.bound h
  empty := w.empty

theorem finish (h : (F G.last).member x) : L.point G.last x = L.len x := w.rows.finish h

end Laws
end Tariff
end
end R5HighEvents
