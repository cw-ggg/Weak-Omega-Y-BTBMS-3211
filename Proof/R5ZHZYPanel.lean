import R5ZHZYPanelBound
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace R5ZHZYPanel
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open R4Forest R5WModelReview R5WChoose OneY.PairPTO.ACA Second R5WDescent R5WRegister R5ZHZYScan R5ZHZYScan.Times
open R5WArrivals (Test lift₁ lift₂)
open R5ZHZYCore (Clock RawData)
open R5ZHZYTrace (Run Tab Rules Expressed)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {M : Bare.Ground V}
  {X : Input M.toHeadData R d u (k+1) b} {D : Clock X}
  {B : Tab M.toHeadData (k+1)} {W : X.E → Row M.toHeadData} {F : Rules (k+1)} {a z : Old V}
local notation "H₀" => M.toHeadData

variable (gl : Bare.Global M.toHeadData (k+2)) (raw : RawData D z)

include gl in
theorem boundary (v : X.Done W) (same : ∀ e, before X.code 0 e → W e = D.rows B e)
    (run : Run F a B) (p : Narrow D → Cofinal D B) :
    ∀ s, Window s (fun x => ∀ e, before X.code 0 e → (W e).take x) := by
  by_cases many : ∀ e, before X.code 0 e → ∃ t, before X.code 0 t ∧ e < t
  case neg =>
    push Not at many
    obtain ⟨e,l,h⟩ := many
    exact window run (covered v.run same (of_last e l h))
  let S := {i | ∃ e, before X.code 0 e ∧ D.block e = i}
  have ne : S.Nonempty := ⟨_,X.startCut,by trivial,rfl⟩
  obtain ⟨i,m,t⟩ := (Set.toFinite S).exists_maximalFor id S ne
  have top : LastBlock D i := by
    intro e l
    exact le_of_not_gt fun a => a.not_ge (t ⟨e,l,rfl⟩ a.le)
  by_cases small : ∃ q, ∀ e, before X.code 0 e → D.block e = i → D.tick e < q
  · exact window run (covered v.run same (p ⟨i,top,small,m,many⟩))
  push Not at small
  intro s
  obtain ⟨e,l,h⟩ := stabilize v D gl i top small s
  have bit : Expressed B (W e).take := by
    rw [same _ l]
    exact D.expressed X.layout.stamp B l 1
  obtain ⟨u,w⟩ := window run bit s
  exact ⟨u,fun x mx => (w x mx).trans (h x mx)⟩

/-- 不要求每个价位存在，无实切的时钟格可以留空。 -/
def Finish (D : Clock X) (z : Old V) := Narrow D →
  ∀ f, R5ZHZYCore.Correct X D f z → ∀ T, Run (R5ZHZYCore.rules H₀ f (k+1)) z T → Cofinal D T

theorem finish_old (p : Narrow D → ∃ u : Old V,
    (∀ x, Mem (part V) x u → ∃ e, before X.code 0 e ∧ D.name e = x) ∧
    ∀ e, before X.code 0 e → ∃ t, before X.code 0 t ∧ e ≤ t ∧ Mem (part V) (D.name t) u) :
    Finish D z := by
  intro n _ _ _ _
  obtain ⟨s,a,b⟩ := p n
  exact ⟨fun x => Mem (part V) x s,⟨1,.mem 0 1,fun _ => s,fun _ => Iff.rfl⟩,a,b⟩

include gl raw in
theorem initial : Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) := by
  obtain ⟨_,_,_,r,_⟩ := R5ZHZYCore.front M gl raw
  exact rank raw r

include gl raw in
theorem squares (v : X.Done W) (p : Finish D z) :
    Square V (fun x y => X.cost.rank x ≤ X.cost.rank y) ∧
    ∀ e, X.startCut < e → ∀ a, Square V (R5ZHZYScan.Edge (X.T W e) a) := by
  have mid := R5ZHZYCore.middle_of_front v.visible (fun e _ => v.run e) v.mid
  obtain ⟨f,c,T,r,_,_,w,h,s⟩ := R5ZHZYCore.execute M gl raw mid
  obtain rfl := Plan.unique X.layout.stamp v.visible h.visible v.run h.run
  refine ⟨rank raw r,fun e l => edge l (read v s raw r e) ?_⟩
  exact members v s raw r gl (boundary gl v s r (fun n => p n f c T r)) e

include gl raw in
theorem assemble {I : Type} [LinearOrder I] {key : Old V → I} {r : Ranking H₀}
    (v : X.Done W) (p : Finish D z) (l : X.Links W)
    (exit : ∀ a q, (W X.terminal).keep a → Issued H₀ a q → X.Exit key r W a q) :
    X.Local key r W := by
  obtain ⟨rank,edge⟩ := squares gl raw v p
  exact ⟨rank,fun e h a _ => edge e h a,l,exit⟩
end
end R5ZHZYPanel
