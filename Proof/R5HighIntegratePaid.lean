import R5HighIntegratePriority
import R5HighBlocksActual
import R5HighBillsLedger

/-! 由同一首切的账本、实选回传和比较迹给实选的每个字母付款。 -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 13000
namespace R5HighIntegrate
open OmegaY.PTO.Gap Thin Reduct HeadClock OneY.PairPTO.ACA Second Function
open HeadClock.OldDef (Base Obj)
open R5HighUp R5HighPrice R5WPrices
open R5HighAux.Old (Oracle Stored Solves)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {S : Obj B → Oracle K (n+6) B}
  {p : Bodies K n} {q : R5HighRoot.Search K 1}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C)
  (w : Ready B) (st : Stored B S) (sol : Solves p.tables z (S z))
  (agree : q.Agrees e.X e.key z) (eq : p.start = q.start)
  (back : ∀ x, selected S z x → (e.X.slice e.key).selected x)
local notation "tar" => physicalTable e.sound e.complete e.X.names t K n
local notation "Y₀" => Table.active tar (selected S z) (selected_def st z)
include w sol agree eq back

theorem paid (rs : ∀ x, selected S z x → (tar).Row x) (b : Letters e.split t.alpha) :
    R5HighCover.Paid e t st rs b := by
  have stock := R5HighBills.stock e st sol agree eq
  obtain ⟨X,_,_⟩ := R5HighSend.sourceFacts e.X e.key e.book stock
  have pick (u : (Y₀).Occ) : (e.X.slice e.key).selected u.val.1 :=
    back _ ((Table.active_iff (T:=tar) (selected_def st z) _ _).mp u.property).1
  have log (u : (Y₀).Occ) (i) (hi : i < R5WKeys.lengthAt e.R B.H u.val.1) :
      Logged e.R B.H u.val.1 (val e.R (col e.R B.H u.val.1) i) := by
    obtain ⟨_,_,l⟩ := stock.loaded (pick u)
    exact X.logged (pick u) l hi
  have act := Table.actual (selected_def st z) rfl (R5HighCover.clear e t) rs
  let Y : R5HighBlocks.Request B.H e.R (decoderFor (K+1))
      (R5WCrossJoin.query (decoderFor (K+1)) (R5WEqualityAudit.checks (K+1))) e.R.toRaw := {
    d := e.d
    t := e.t
    root := e.X
    base := w.fuse
    E := R5WReselectReview.test (K+1)
    cert := (R5WReselectReview.extended (R5WEqualityAudit.checks (K+1))).1
    history := e.book
    b := e.check
    sound := e.sound
    A := e.A
    B := e.B
    C := C
    K := e.L
    ord := e.order
    P := e.split
    k := e.key
    scale := e.scale
    value := e.value
    trim := t
    top := e.complete
    read := e.reads
    letters := b
    rows := Y₀
    audit := act.audit
    active := R5HighCover.active w st sol
    picked := pick
    within := act.length
    logged := log
    priority := priority e agree w st sol }
  exact fun j => R5HighBlocks.Order.actual j.succ Y

end
end R5HighIntegrate
