import R5HighEventsScan

/-! 任意相邻事件上，若有幸存记录移动，则全部幸存记录使用同一价格阈值。 -/
set_option autoImplicit false
namespace R5HighEvents.Tariff.Laws
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock HeadClock.OldDef R5WDescent R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {B : Base} {K n : ℕ} {G : Grid K n B} {Key Size : Type}
  {L : Tariff G} {F : G.E → Fibre B.H Key Size} {c : Carrier F}
  (w : L.Laws c) {u e : G.E} {x : Obj B}
include w

theorem change (l : u < e) (adj : ∀ t, t < e → t ≤ u) (h : (F e).member x)
    (m : L.point u x ≠ L.point e x) :
    ∃ a : G.active (L.cost x (L.point u x)), u = G.cut a false ∧ e = G.cut a true := by
  letI := numOrder B.H
  have early := step (c:=c) h l.le
  have moved := (w.mono x u e l.le h).lt_of_ne m
  obtain ⟨b,t⟩ := (w.point_iff h _).mp moved
  have g : u.val < G.bill (L.cost x (L.point u x)) :=
    lt_of_not_ge fun f => (w.first early).1 ⟨b,f⟩
  rcases (w.prior h b t).1 with a|a
  · rw [a,G.bill_free] at g
    exact ((G.bounds _).1.not_gt g).elim
  rw [G.bill_active a] at g t
  have eq : e = G.cut a true := le_antisymm (le_of_not_gt fun k => (adj _ k).not_gt g) t
  refine ⟨a,?_,eq⟩
  exact le_antisymm ((G.adjacent a).2 u g) (adj _ ((G.adjacent a).1.trans_le eq.ge))

theorem threshold (l : u < e) (adj : ∀ t, t < e → t ≤ u) (h : (F e).member x)
    (m : L.point u x ≠ L.point e x) : letI := numOrder B.H
    L.point u x < L.len x ∧ ∀ y, (F e).member y → ∀ j, j < L.len y →
      (j < L.point u y ↔ L.cost y j < L.cost x (L.point u x)) ∧
      (j < L.point e y ↔ L.cost y j ≤ L.cost x (L.point u x)) := by
  letI := numOrder B.H
  obtain ⟨a,b,d⟩ := w.change l adj h m
  refine ⟨((w.mono x u e l.le h).lt_of_ne m).trans_le (w.bound h),?_⟩
  intro y s j t
  rw [w.point_iff (step (c:=c) s l.le),w.point_iff s,and_iff_right t,and_iff_right t]
  exact ⟨(iff_of_eq (congrArg (fun g : G.E => G.bill (L.cost y j) ≤ g.val) b)).trans
    (G.left_iff a _),(iff_of_eq (congrArg (fun g : G.E => G.bill (L.cost y j) ≤ g.val) d)).trans
    (G.right_iff a _)⟩

end R5HighEvents.Tariff.Laws
