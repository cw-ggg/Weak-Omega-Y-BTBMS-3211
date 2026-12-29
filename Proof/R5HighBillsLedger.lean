import R5HighBillsRegistry

/-! 首切实选由旧行解读出。用同一历史账本检查所有传到中切的物理行。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock Function OneY.PairPTO.ACA
open HeadClock.OldDef (Base Obj)
open R5HighPrice R5WPrices R5HighEvents R5HighUp
open R5HighAux.Old (Oracle Stored Solves)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {K n : ℕ} {B : Base} {S : Obj B → Oracle K (n+6) B} {z : Obj B}
  {p : Bodies K n} {q : R5HighRoot.Search K 1}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C) (w : Ready B) (chk : Checks B (K+1) n)
  (st : Stored B S) (sol : Solves p.tables z (S z))
  (agree : q.Agrees e.X e.key z) (eq : p.start = q.start)
  (back : ∀ x, selected S z x → (e.X.slice e.key).selected x)
local notation "tar" => physicalTable e.sound e.complete e.X.names t K n

include st sol agree eq in
theorem stock : R5HighSend.Stock e.R B.H e.X.u (e.X.slice e.key).selected := by
  have g := (R5HighRoot.readable e.X e.key q.query eq agree.hits st sol).1
  refine ⟨e.X.names,e.X.ad,g,?_⟩
  intro x h
  obtain ⟨a,r,ch,reg⟩ := e.X.parent e.key h
  refine ⟨a,r,ch,fun z => (reg.resolve_right fun p => p.1.ne z.symm).2,fun t => ?_⟩
  obtain ⟨_,l,ticket,_,b⟩ := reg.resolve_left fun p => t.ne p.1.symm
  exact ⟨l,ticket,b⟩

include chk st sol agree eq back in
theorem rows : ∀ x, selected S z x → (tar).Row x := by
  obtain ⟨X,dx,_⟩ := R5HighSend.sourceFacts e.X e.key e.book (stock e st sol agree eq)
  exact fun x m => R5HighSend.physical X chk (by rw [dx]; exact e.term) e.complete rfl (back x m)

local notation "rs" => rows e t chk st sol agree eq back
include w sol agree in
theorem paid {s : Syntax K n} (b : Letters e.split t.alpha)
    (pay : R5HighCover.Paid e t st rs b) (read : s.Reads e t b st rs) :
    ∃ a : Ranks B.H C K, let f : Fees (B:=B) e := ⟨C,t,tar,rfl,a⟩
      Active.Reads (f.book S) s.cost z ∧ (∀ x, (f.book S).middle x → f.tar.ready f.ranks x) ∧
      (f.book S).Graph :=
  Syntax.fees read (R5HighCover.paidInitial e t w st sol agree rs b pay)

end
end R5HighBills
