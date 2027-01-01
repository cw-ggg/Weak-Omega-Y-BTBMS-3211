import R5ZCantorLiftFrontierPaired
/-! Every requested inner head is already computable in the paired segment.
    Requests use the original indices and one finite common budget. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZFrontBound (Cut J)
open R5ZHeadWF (yFace bFace wellY wellB)
open R5ZTipDepth (Machine limit inner)
open R5ZTipDescent (Entry)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α}
  {U : α → Prop} {V : β → Prop}

omit [LinearOrder β] in
theorem getCut (A : LiftRun α) (U : α → Prop)
    (a : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop)) :
    ∃ h, Cut A F U h := by
  by_cases e : ∀ z, A.Level F 0 z → U z
  · exact ⟨none,e⟩
  obtain ⟨x,c⟩ := first (well A a) e
  exact ⟨some x,c⟩

def Available (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) (V : β → Prop) (l : List α) : Prop :=
  ∃ n, ∀ m ≥ n, ∀ x ∈ l, ∃ y, V y ∧ Tracks F G x y ∧ A.stable x = D.stable y ∧
    R5ZTipDepth.run A D P m x = some y ∧ R5ZTipDepth.run D A Q m y = some x

theorem available (a : Hull.Result A D F G U V (limit A D P) (limit D A Q))
    {l : List α} (v : ∀ x ∈ l, U x) : Available A D F G P Q V l := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ i => False.elim (List.not_mem_nil i)⟩
  | cons x l ih =>
    obtain ⟨n,w⟩ := ih (fun z i => v z (List.mem_cons_of_mem _ i))
    have j := v x List.mem_cons_self
    obtain ⟨y,e,t,k⟩ := a.seg.out x j
    obtain ⟨b,f⟩ := R5ZTipDepth.success.mp e
    obtain ⟨c,g⟩ := R5ZTipDepth.success.mp (a.ret x j y e)
    refine ⟨max n (max b c),?_⟩
    intro m h z i
    obtain ⟨q,s⟩ := max_le_iff.mp h
    rcases List.mem_cons.mp i with rfl|r
    · exact ⟨y,t,k,a.st _ j _ e,R5ZTipDepth.grow (max_le_iff.mp s).1 f,
        R5ZTipDepth.grow (max_le_iff.mp s).2 g⟩
    exact w m q z r

variable {I : Word → Prop} {K : Forest → Prop} {L : Machine Word Forest} {M : Machine Forest Word}
    (p : Paired yRun bRun yFace bFace L M I K)
include p

theorem requestsY {x : Word} (h : First (yRun.Level yFace 0) I x) (e : Entry yFace L x) :
    ∃ k, Cut bRun bFace K k ∧ Available yRun bRun yFace bFace L M (J bFace k) (inner L x) := by
  obtain ⟨k,d⟩ := getCut bRun K wellB
  have c : Cut yRun yFace I (some x) := h
  refine ⟨k,d,available (segments p c d).2.1 ?_⟩
  intro z i
  exact ⟨(e z i).1,fun t mt => (Option.some.inj mt : x = t) ▸ (e z i).2⟩

theorem requestsB {y : Forest} (h : First (bRun.Level bFace 0) K y) (e : Entry bFace M y) :
    ∃ k, Cut yRun yFace I k ∧ Available bRun yRun bFace yFace M L (J yFace k) (inner M y) := by
  obtain ⟨k,c⟩ := getCut yRun I wellY
  have d : Cut bRun bFace K (some y) := h
  refine ⟨k,c,available (segments p c d).2.2.1 ?_⟩
  intro z i
  exact ⟨(e z i).1,fun t mt => (Option.some.inj mt : y = t) ▸ (e z i).2⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
