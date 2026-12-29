import R5HighEventsRegister
import R5HighEventsPoint
import R5HighEventsPrice

/-! 从实价图、真实行解和首切读回取得可读事件时钟及末切全付。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5HighEvents.Book
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old R5HighCuts R5WDescent OneY.PairPTO.ACA R5HighPrice R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {d K n : ℕ} {D : R5WCode.Decoder d}
  {A C J Key Size : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : R5WPrices.Alphabet A C}
  {T : Table R D P F K n} {z : Ranks B.H C K} (b : Book T z Key Size)

def Graph : Prop := ∀ {X : Type} {Γ : Set (X → B.U)} (x : X → Obj B), Term Γ (old ∘ x) →
  ∀ i : X → Num B.V, Term Γ (nat ∘ i) →
  ∀ (h : Fin (n+2)) (v : X → Time K B), (∀ j, Term Γ (fun y => mark (ofLex (v y) j))) →
    Def B.V Γ (fun y => b.middle (x y) ∧ i y < T.len (x y) ∧
      T.cost z (x y) (i y) = toLex (.inr (toLex (h,v y))))

theorem graph_of_reads {S : Obj B → Oracle K (n+6) B} {v : Obj B} {f : Active.Registry K n}
    (w : Active.Reads b f v) (st : Stored B S) (eq : b.oracle = S v) : b.Graph := by
  intro X Γ x px i pi h t l
  let row := R5HighUp.priceIndex h
  let σ := fun y => HeadClock.OldDef.Hist.cons (HeadClock.OldDef.num B (i y))
    (HeadClock.OldDef.Hist.cons (x y) (R5HighBody.base (t y) v))
  let u := fun j : Fin (K+1) => j.val+2
  have ds (y) : digits B (t y) = σ y ∘ u := by
    funext j; simp only [σ,u,comp_apply,HeadClock.OldDef.Hist.cons,R5HighBody.base,inputs,dif_pos j.isLt]
  have term (j) : Term Γ (fun y => (σ y j).val) := by
    rcases j with _|_|j
    · exact pi
    · exact px
    change Term Γ (fun y => (inputs (digits B (t y)) v v j).val)
    unfold inputs; split_ifs
    · exact l _
    all_goals exact Term.const _
  obtain ⟨q,a⟩ := removeMask row (f row h rfl) u
  have mid : Def B.V Γ (fun y => b.middle (x y)) := by
    unfold middle; rw [eq]
    exact R5HighBody.chosen_bound st 2 (t:=fun _ => toLex fun _ => zero B.H) (z:=fun _ => v)
      (x:=x) (fun _ => Term.const _) (Term.const _) px
  refine (mid.and (q.bounded st (v:=σ) (z:=fun _ => v) term (Term.const _))).congr ?_
  intro y
  apply and_congr_right
  intro m
  rw [← eq,a _ _ _ (ds y)]
  exact w row h rfl _ _ _ m _

namespace Graph
variable {b} (g : b.Graph)
include g

theorem registered : R5HighEmbed.Registered b.live := by
  intro X Γ h v t
  have a : Def B.V Γ (fun y => ∃ x i, b.middle x ∧ i < T.len x ∧
      T.cost z x i = toLex (.inr (toLex (h,v y)))) := by
    refine exOld B.H ?_
    intro Y Δ π m x p
    refine Def.existsNum B.H ?_
    intro Z Θ ρ r i l
    exact g (x ∘ ρ) (r.term p) i l h (v ∘ π ∘ ρ) (fun j => (m.trans r).term (t j))
  exact a.congr fun _ => exists_congr fun _ => exists_and_left

theorem detectable : b.grid.Detectable := R5HighEmbed.detectable g.registered

theorem priced : b.Priced := by
  intro x m X Γ i l h v t
  exact (g (Γ:=Γ) (fun _ => x) (Term.const _) i l h v t).congr fun _ => and_iff_right m

variable [LinearOrder Key] {I : Inputs B.H} {β : b.grid.E → Label B.H}
    {v : Obj B} {S : Obj B → Oracle K (n+6) B}
    {rows : R5HighBody.Rows K n} {start : Code K 1}

theorem paid (q : b.physical.Program b.history I β v rows start)
    (clear : Clear T) (physical : ∀ x, b.middle x → T.Row x)
    (ready : ∀ x, b.middle x → T.ready z x)
    (st : Stored B S) (eq : b.oracle = S v)
    (data : TableData (Grid.Detectable.events g.detectable) b.Y) (sheet : Sheet (Grid.Detectable.events g.detectable) b.Y β)
    (slots : I.slots = R5WFreeze.slots R T.names) :
    letI := numBot (H:=B.H) I.h
    (∀ e, (∃ a d, (b.Y e).candidate I.D a d) → (b.Y e).leastBad I.D (β e)) →
    ∃ (c : Carrier b.Y) (r : Register (Grid.Detectable.events g.detectable) c I.slots β),
      r.kept = b.history.marks ∧ c.chosen = b.history.pick ∧
      c.chosen = (fun e => (I.event b.Y β b.history.marks e).selected) ∧
      (T.tariff z b.grid).Laws c ∧
      ∀ x, (b.Y b.grid.last).member x → b.physical.L.point b.grid.last x = T.len x ∧
        (b.Y b.grid.last).name x = ⊥ := by
  letI := numBot (H:=B.H) I.h
  intro least
  obtain ⟨c,r,k,u,l⟩ := q.assemble g.detectable T.names st eq data sheet slots least
  have w := b.laws clear g.priced physical ready c u
  exact ⟨c,r,k,u,l,w,fun _ h => ⟨w.finish h,w.rows.spent h⟩⟩

end Graph
end
end R5HighEvents.Book
