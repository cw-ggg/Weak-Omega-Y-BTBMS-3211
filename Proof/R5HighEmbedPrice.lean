import R5HighEmbedClock
import R5HighPrice

/-! 把完整归约价的比较接到实际的表号和旧序数键。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock.OldDef Function
open R5HighEvents R5HighPay R5HighPrice OneY.PairPTO.ACA Second
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5HighAux.Old (Oracle Env digits)
noncomputable section
variable {B : Base} {A C J : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  [Zero (Reduct.Num B.V)] {d K n : ℕ} {D : R5WCode.Decoder d}
local instance : LinearOrder (Reduct.Num B.V) := numOrder B.H
variable {R : RawModel (Tests B.V)}
variable {P : R5WKeys.Parts B.H A J} {F : R5WPrices.Alphabet A C} {M : Table R D P F K n}
  {z : Ranks B.H C K} {x y : Obj B} {i j : Reduct.Num B.V}
  {live : Price B.H (n+1) K → Prop}

theorem price_cuts (h : M.Row x) (g : M.Row y) (l : i < M.len x) (r : j < M.len y)
    (cov : ¬ M.blank x i → ¬ M.blank y j → M.covered z x i ∧ M.covered z y j)
    (a : (Grid.actual live).active (M.cost z x i))
    (b : (Grid.actual live).active (M.cost z y j)) (u v : Bool) :
    (Grid.actual live).cut a u < (Grid.actual live).cut b v ↔
      R5WChanges.Diff (M.full x i) (M.full y j) ∨ M.full x i = M.full y j ∧ u < v :=
  (Grid.actual live).slot_lt.trans (or_congr (h.cost_lt g l r cov)
    (and_congr (h.cost_eq g l r cov) Iff.rfl))

theorem bill_strict (live : Price B.H (n+1) K → Prop) (h : M.Row x) (w : M.ready z x) :
    StrictMonoOn ((Grid.actual live).bill ∘ M.cost z x) (Set.Iio (M.len x)) :=
  fun _ a _ b l => (Grid.actual live).bill_strict (h.increasing w a b l)

theorem high_read (a : live (M.price z x i)) (b : Bool)
    (T : Oracle K (n+6) B) {s : Env B} {u : Aux.Keys K ℕ}
    (l : ∀ j, ordObj B (z.rank j (M.segment x i j)) = s (u j)) (y : ℕ) :
    (read (R5HighUp.priceIndex (M.sheet x i)) u b y).eval T s ↔
      atEvent T ((Grid.actual live).cut (q:=toLex (.inr (M.price z x i))) a b) (s y) :=
  event_read (q:=toLex (.inr (M.price z x i))) (live:=live) a b T (u:=u) (s:=s) (funext l) y

theorem high_bound {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K (n+6) B}
    (h : R5HighAux.Old.Stored B T) (b : Bool) {x : X → Obj B} {i : X → Reduct.Num B.V}
    (a : ∀ y, live (M.price z (x y) (i y)))
    (e : ∀ j, BoundedDef.Def B.V Γ (fun y => M.sheet (x y) (i y) = j))
    {d p : X → Obj B}
    (l : ∀ j, BoundedDef.Term Γ (fun y => (ordObj B (z.rank j (M.segment (x y) (i y) j))).val))
    (t : BoundedDef.Term Γ (fun y => (d y).val)) (w : BoundedDef.Term Γ (fun y => (p y).val)) :
    BoundedDef.Def B.V Γ (fun y => atEvent (T (p y)) ((Grid.actual live).cut
      (q:=toLex (.inr (M.price z (x y) (i y)))) (a y) b) (d y)) := by
  let v := fun y => toLex (fun j => z.rank j (M.segment (x y) (i y) j))
  refine (BoundedDef.Def.any B.H.height (fun j => (e j).and
    (read_bound h (R5HighUp.priceIndex j) b (t:=v) (x:=d) (z:=p) l t w))).congr ?_
  intro y
  simp only [exists_eq_left']
  rfl

/-- 段秩可以经有界图查询，无需作为自由对象槽给定。 -/
theorem high_graph_bound {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K (n+6) B}
    (h : R5HighAux.Old.Stored B T) (b : Bool) {x : X → Obj B} {i : X → Reduct.Num B.V}
    (a : ∀ y, live (M.price z (x y) (i y)))
    (e : ∀ j, BoundedDef.Def B.V Γ (fun y => M.sheet (x y) (i y) = j))
    {d p : X → Obj B}
    (l : ∀ {Y : Type} {Δ : Set (Y → B.U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ j (v : Y → Ord B), BoundedDef.Term Δ (fun y => (ordObj B (v y)).val) →
        BoundedDef.Def B.V Δ (fun y => z.rank j (M.segment (x (π y)) (i (π y)) j) = v y))
    (t : BoundedDef.Term Γ (fun y => (d y).val)) (w : BoundedDef.Term Γ (fun y => (p y).val)) :
    BoundedDef.Def B.V Γ (fun y => atEvent (T (p y)) ((Grid.actual live).cut
      (q:=toLex (.inr (M.price z (x y) (i y)))) (a y) b) (d y)) := by
  let f := fun y => toLex (fun j => z.rank j (M.segment (x y) (i y) j))
  have g : BoundedDef.Def B.V Γ (fun y => ∃ v : R5HighAux.Old.Time K B, f y = v ∧
      ∃ j, M.sheet (x y) (i y) = j ∧ T (p y) (R5HighUp.priceIndex j)
        (encode B K (toLex (v,b))) (d y)) := by
    refine exTime ?_
    intro Y Δ π m v r
    refine BoundedDef.Def.and ?_ (BoundedDef.Def.any B.H.height (fun j =>
      ((e j).comp π m).and (read_bound h (R5HighUp.priceIndex j) b (t:=v) (x:=d ∘ π)
        (z:=p ∘ π) r (m.term t) (m.term w))))
    exact (BoundedDef.Def.finite B.H.height (fun j => l π m j (fun y => ofLex (v y) j)
      (r j))).congr fun _ => funext_iff.symm.trans ofLex.injective.eq_iff
  refine g.congr fun y => ?_
  simp only [exists_eq_left']
  rfl

end
end R5HighEmbed
