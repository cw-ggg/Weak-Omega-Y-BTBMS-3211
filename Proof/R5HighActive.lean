import R5HighActiveStock
import R5HighUpPoint

/-! 以同一程序覆盖所有实切和所有标签。首切从原图构造，后切只看更早的实选位。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
namespace R5HighActive
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second Function
open R5HighAux.Old R5HighBody R5HighRoot R5WDescent R5HighUp R5HighEvents
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {G : Grid K n B}
local infixr:67 " ::: " => Hist.cons

def member (active point : Tables K (n+6)) : Tables K (n+6) := fun i =>
  if i.val = 0 then stock K _ else
    .both (reindex (everyPrior i active true) (0 ::: (fun j => j+2)))
      (someNum (.both (reindex (point i) (0 ::: 1 ::: (fun j => j+3))) labelAt))

theorem prior_eval (A : History G) (active : Tables K (n+6))
    (act : ∀ i t, (active i).eval (earlier A.table i t) (R5HighBody.base t z) ↔ G.Valid (toLex (i,t)))
    (sel : ∀ x, A.table 0 (bottom K B) (chosen B x) ↔ A.start.selected x) (u : G.E) (x : Obj B) :
    (everyPrior (ofLex u.val).1 active true).eval (earlier A.table (ofLex u.val).1 (ofLex u.val).2)
      (x ::: R5HighBody.base (ofLex u.val).2 z) ↔ A.pool u x := by
  refine (prior_iff (valid:=G.Valid) _ _ _ _ _ _ _ (fun k t _ => act k t)).trans ?_
  rw [Prod.mk.eta,toLex_ofLex]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  unfold History.pick
  split
  · next h => rw [(Grid.first_iff w).mp h]; exact sel x
  exact Iff.rfl

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : R5HighUp.Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) (active : Tables K (n+6)) {point : Tables K (n+6)}

/-- 逐行语义只在后切的预选交上要求游标正确性。 -/
theorem member_on
    (hp : ∀ u : (f.book T).grid.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
      i.val ≠ 0 → ∀ x, ((f.book T).Y u).member x → ∀ j,
      (point i).eval (earlier (T z) i t) (num B j ::: x ::: R5HighBody.base t z) ↔
        (f.book T).physical.L.point u x = j)
    (act : ∀ i t, (active i).eval (earlier (T z) i t) (R5HighBody.base t z) ↔
      (f.book T).grid.Valid (toLex (i,t)))
    (sel : ∀ x, T z 0 (bottom K B) (chosen B x) ↔ (e.X.slice e.key).selected x) :
    R5HighChoice.Member (member active point) (f.book T).history z (f.book T).Y := by
  intro u i t a x
  by_cases h : i.val = 0
  · have q := (Grid.first_iff u).mp h
    rw [q,f.first T]
    rw [member,if_pos h]
    exact stock_eval e _ _ _
  rw [member,if_neg h,R5HighBody.both_eval]
  have m := prior_eval (z:=z) (f.book T).history active act sel u x
  have l := ((f.book T).grid.bounds u).1.lt_of_ne (fun w => h ((Grid.first_iff u).mpr w.symm))
  have p := (f.book T).physical.later (f.book T).history u ⟨⟨_,l⟩⟩ x
  refine Iff.trans (and_congr ((use_eval _ _ ?_).trans (m.trans p.symm)) Iff.rfl) (and_congr_right ?_)
  · funext k; cases k <;> rfl
  intro mem
  rw [someNum_eval]
  refine Iff.trans (exists_congr fun j => (R5HighBody.both_eval _ _).trans
    (and_congr ((use_eval _ _ ?_).trans (hp u h x mem j)) (labelAt_eval e.R e.X.names _ _ _))) ?_
  · funext k; rcases k with _|_|k <;> rfl
  rw [exists_eq_left']
  exact Iff.rfl

theorem member_eval (hp : Point point (f.book T).history z (f.book T).physical.L)
    (act : ∀ i t, (active i).eval (earlier (T z) i t) (R5HighBody.base t z) ↔
      (f.book T).grid.Valid (toLex (i,t)))
    (sel : ∀ x, T z 0 (bottom K B) (chosen B x) ↔ (e.X.slice e.key).selected x) :
    R5HighChoice.Member (member active point) (f.book T).history z (f.book T).Y :=
  member_on f T active (fun u _ x _ => hp u x) act sel

/-- 通过真实首行程序取得实选位。此处不使用任何后切的成员正确性。 -/
theorem selected (p : Programs K n) (sol : Solves p.plan.bodies.tables z (T z))
    (m : (p.search 0).member = stock K 1)
    {less : Tables K (n+6)} (l : (p.search 0).less = less 0)
    (hl : R5HighChoice.Less less (f.book T).history z (f.book T).Y)
    (pr : ∀ a x y, (p.search 0).priority.eval (Syntax.empty K B)
      (x ::: y ::: Selection.label B a ::: R5HighBody.base (bottom K B) z) ↔
        e.X.inputs.p.rank x ≤ e.X.inputs.p.rank y) :
    ∀ x, T z 0 (bottom K B) (chosen B x) ↔ (e.X.slice e.key).selected x := by
  have h : Selection.Uniform (p.search 0) (Syntax.empty K B) (R5HighBody.base (bottom K B) z)
      e.X.inputs (e.X.raw e.key) := by
    intro a
    refine ⟨fun x => ?_,fun x y => ?_,pr a⟩
    · rw [m]; exact stock_eval e _ _ _
    rw [l,← Syntax.mask (T z),← f.first T]
    exact hl (f.book T).grid.first a x y
  have q : (Selection.positive (p.search 0)).Agrees e.X e.key z := Selection.positive_eval h
  have eq : p.plan.bodies.start = (Selection.positive (p.search 0)).start := rfl
  exact R5HighRoot.members e.X e.key _ eq sol q.hits

end
end R5HighActive
