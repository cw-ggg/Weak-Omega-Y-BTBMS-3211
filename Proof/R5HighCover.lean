import R5HighCoverMiddle
import R5HighCoverPool
import R5HighUpRows

/-! 闭根母列与跨层首池。只对第二行实选的实际正高前缀逐段使用付款证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WGoodPart R5WPrices R5HighPrice R5HighUp R5WDescent
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Oracle Stored Solves)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {S : Obj B → Oracle K (n+6) B}
  {p : Bodies K n} {q : R5HighRoot.Search K 1}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C)
  (w : Ready B) (st : Stored B S) (sol : Solves p.tables z (S z))
  (agree : q.Agrees e.X e.key z)

local notation "tar" => physicalTable e.sound e.complete e.X.names t K n

theorem clear : R5HighEvents.Book.Clear tar :=
  fun _ _ h => blank_iff e.sound e.complete e.X.names e.check t h

variable (rows : ∀ x, selected S z x → (physicalTable e.sound e.complete e.X.names t K n).Row x) (b : Letters e.split t.alpha)
local notation "audit₀" => Actual.audit (Table.actual (selected_def st z) rfl (clear e t) rows)

def Paid : Prop := ∀ j : Fin (K+1), ∃ W : Blocks B.H (e.X.raw e.key)
    (R5WBlocks.pool e.R e.d B.H e.X.key e.X.r) (Used audit₀ j.succ) b.code,
  Payments W (Set.range e.X.u) (e.X.slice e.key).selected

include w st sol agree

theorem letters_of_paid (pay : Paid e t st rows b) :
    (∀ j : Fin (K+1), SmallLetters audit₀ b j.succ) ∧
    (∀ j : Fin (K+1), NoLetters audit₀ b j.succ) := by
  constructor
  · intro j
    obtain ⟨W,r⟩ := pay j
    exact bound w.fuse W r (raw_bound w.fuse e.R e.X e.key)
  intro j v old dec live
  obtain ⟨W,r⟩ := pay j
  letI := numBot (H:=B.H) e.X.h
  refine stop w.fuse W r e.X.h b.inj old live e.X.F e.X.adm ?_ (agree.selected w st sol) ?_
  · rintro _ ⟨i,rfl⟩
    exact e.X.closed.selected e.X.r.sizeFirst i
  exact fun {_ _} l => dec _ _ l

theorem paidInitial (pay : Paid e t st rows b) :
    ∀ j : Fin (K+1), Initial audit₀ b j.succ := by
  obtain ⟨sm,no⟩ := letters_of_paid e t w st sol agree rows b pay
  exact middleInitial w st sol rfl (clear e t) rows b sm no

theorem fees (pay : Paid e t st rows b) :
    ∃ z' : Ranks B.H C K,
      let f : Fees (B:=B) e := ⟨C,t,tar,rfl,z'⟩
      (∀ x, (f.book S).middle x → f.tar.ready f.ranks x) ∧ (f.book S).Graph := by
  exact graphOfInitial (selected_def st z) rfl (clear e t) rows b
    (paidInitial e t w st sol agree rows b pay)

end
end R5HighCover
