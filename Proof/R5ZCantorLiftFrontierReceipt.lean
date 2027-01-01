import R5ZCantorLiftFrontierPacked
/-! Inverting the recorded calls uses only their graph, in the original order.
The tree budget stays fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipStruct (Out batch_nil unbatch batch_cons Packet Stage chargeSupport)
variable {α β X Z : Type} {G : α → β → Prop} {go : X → Out α β Z} {back : Z → Out β α X}
  {left : X → List ℕ} {right : Z → List ℕ}

def Receipt (G : α → β → Prop) (go : X → Out α β Z) (back : Z → Out β α X)
    (left : X → List ℕ) (right : Z → List ℕ) (x : X) :=
  ∀ {log y}, go x = some (log,y) → back y = some (log.map Prod.swap,x) ∧
    (∀ p ∈ log, G p.1 p.2) ∧ ∀ i, i ∈ left x ↔ i ∈ right y

theorem receipts {l : List X} (c : ∀ x ∈ l, Receipt G go back left right x) :
    Receipt G (R5ZTipStruct.batch go) (R5ZTipStruct.batch back)
      (List.flatMap left) (List.flatMap right) l := by
  induction l with
  | nil =>
    intro log y e
    rw [batch_nil] at e;cases e
    exact ⟨rfl,by simp,fun _ => Iff.rfl⟩
  | cons x l ih =>
    intro log y e
    obtain ⟨_,_,_,_,a,b,rfl,rfl⟩ := unbatch e
    obtain ⟨u,r,k⟩ := c x List.mem_cons_self a
    obtain ⟨v,s,j⟩ := ih (fun _ h => c _ (List.mem_cons_of_mem _ h)) b
    refine ⟨by rw [List.map_append];exact batch_cons u v,?_,?_⟩
    · intro t z; exact (List.mem_append.mp z).elim (r t) (s t)
    intro i; simp only [List.flatMap_cons,List.mem_append,k i,j i]

theorem paid {a : α → List ℕ} {b : β → List ℕ} {s : Stage α β} {t : Stage β α}
    {x : ℕ × Packet α} (h : Receipt G s.change t.change (Packet.support a) (Packet.support b) x.2) :
    Receipt G s.price t.price (chargeSupport a) (chargeSupport b) x := by
  obtain ⟨i,x⟩ := x
  intro log y e
  obtain ⟨⟨_,_⟩,u,v⟩ := Option.map_eq_some_iff.mp e
  cases v
  obtain ⟨f,g,j⟩ := h u
  exact ⟨by simp only [Stage.price,f,Option.map_some],g,by simpa only [chargeSupport] using j⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
