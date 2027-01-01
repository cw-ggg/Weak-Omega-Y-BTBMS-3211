import R5ZCantorLiftSelfHead
import R5ZCantorLiftFrontierRun
/-! Preservation of every successful head computation, including callbacks. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace R5Z.Cantor.Queries.LiftRun.Self
open R5ZTipStruct (Ext grows fresh)
open R5ZTipDepth (Machine forward backward)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {P Q : Machine α β}

structure Extends (P Q : Machine α β) : Prop where
  src : Q.src = P.src
  dst : Q.dst = P.dst
  read : Ext P.read Q.read
  write : Ext P.write Q.write
  fuel : ∀ x ts, P.fuel x ts ≤ Q.fuel x ts

theorem Extends.resolve (a : Extends P Q) (A : LiftRun α) (D : LiftRun β) (r : α → Option β) :
    Ext (R5ZTipDepth.resolve A D P r) (R5ZTipDepth.resolve A D Q r) := by
  intro x y e
  obtain ⟨ts,j,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨v,q,t⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨_,a.read _ _ j,Option.bind_eq_some_iff.mpr ⟨v,?_,a.write _ _ t⟩⟩
  rw [a.src,a.dst]
  exact (grows (a:=P.src) (b:=P.dst) (f:=⟨A.site.c.changeSmall D.site.c,r⟩)
    (m:=fresh (P.src.headLeaves x)) (a.fuel x ts)).tree.batch ts v q

theorem Extends.run (a : Extends P Q) (A : LiftRun α) (D : LiftRun β) (n : ℕ) :
    Ext (R5ZTipDepth.run A D P n) (R5ZTipDepth.run A D Q n) := by
  induction n with
  | zero => intro x y h;contradiction
  | succ n ih =>
    intro x y h
    apply Frontier.increase (P:=Q) (u:=R5ZTipDepth.run A D P n) ih
    change R5ZTipDepth.step A D P (R5ZTipDepth.run A D P n) x = some y at h
    unfold R5ZTipDepth.step step at h ⊢
    cases e : A.stable x with
    | false => simpa only [e,Bool.false_eq_true,if_false] using h
    | true =>
      rw [if_pos e,Option.filter_eq_some_iff] at h
      rw [if_pos rfl,Option.filter_eq_some_iff]
      exact ⟨a.resolve _ _ _ _ _ h.1,h.2⟩

theorem yExt : Extends (forward Tower.yPort Tower.bPort) (forward yPort bPort) := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ => le_max_left _ _⟩
  · intro x ts h
    change Tower.yPort.read x = _ at h
    simp only [forward,yPort,h];rfl
  intro ts x h
  change Tower.bPort.write ts = _ at h
  simp only [forward,bPort,h];rfl

theorem bExt : Extends (backward Tower.bPort Tower.yPort) (backward bPort yPort) := by
  refine ⟨rfl,rfl,?_,?_,fun _ _ => le_max_left _ _⟩
  · intro x ts h
    change Tower.bPort.read x = _ at h
    simp only [backward,bPort,h];rfl
  intro ts x h
  change Tower.yPort.write ts = _ at h
  simp only [backward,yPort,h];rfl
end R5Z.Cantor.Queries.LiftRun.Self
