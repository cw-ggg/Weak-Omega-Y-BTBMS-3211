import R5ZFrontPaySourceExample
import R5ZFrontYReturnChecks
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

namespace FailureCase
open R5ZStableScanY (YTree empty up)
open R5ZFullRealY (render writeY)
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

def trees : List YTree :=
  let last : YTree := .mk (.odd 2 [(2,up (1,0)),(2,empty)] []) empty
  let mid : YTree := .mk (.odd 1 [(1,empty),(0,empty)] [last]) empty
  [.mk (.odd 0 [(0,up (0,1)),(0,empty)] [mid]) empty]

def sequence : ℕ → Grant := fun i => if i = 2 then .own 1 else if i = 3 then .back 1 else .own 0

set_option maxRecDepth 16000 in
theorem emitted : render trees = some (body 3 sequence) := by decide +kernel

set_option maxRecDepth 16000 in
theorem wrote : writeY trees = some [4,9,19,40] := by
  have e := emitted
  unfold render at e
  simp only [writeY,R5ZFullRealY.writeBudget,e,R5ZFullWriteY.digits_eq];decide +kernel
open R5ZStableScanY (Y one bCodec yCodec back go)
open R5ZTipStruct (resolveTrees Tree Packet)
open R5ZFullReadY (vacuum)

def ordinary : List (Tree BTBMS.Forest) :=
  let tail : Tree BTBMS.Forest := .mk (.odd 2 [(2,R5ZFullReadY.delta),(2,vacuum)] []) vacuum
  let mid : Tree BTBMS.Forest := .mk (.odd 1 [(1,vacuum),(0,vacuum)] [tail]) vacuum
  [.mk (.odd 0 [(0,.mk [] one),(0,vacuum)] [mid]) vacuum]

set_option maxRecDepth 16000 in
theorem swap (g : BTBMS.Forest → Option Y) (x : BTBMS.Forest) :
    resolveTrees bCodec yCodec (back g) x 9 ordinary = some ([],trees) := by rfl

open R5ZSelfPacketBT (readBT writeBT)
def table : BTBMS.Forest := R5Z.PhysBT.forest [[],[(0,R5ZSelfPacketBT.I 1),(0,.empty)],
  [(1,.empty),(1,.empty),(1,.empty),(0,.empty)],[(2,R5ZSelfPacketBT.D 3),(2,.empty)]]

theorem actual : writeBT 3 ordinary = some table ∧ readBT table = some ordinary := by
  exact ⟨rfl,rfl⟩

theorem convert_table (g : BTBMS.Forest → Option Y) (x : BTBMS.Forest) :
    ((readBT table).bind (resolveTrees bCodec yCodec (back g) x 9)).bind
      (fun result => writeY result.2) = some [4,9,19,40] := by
  rw [actual.2,Option.bind_some,swap,Option.bind_some];exact wrote

open Cert

/-- The last physical column reopens an own grant after a residual grant.
    The failed comparison is already the first one at the relative frontier. -/
structure Rejected (w : Expr) : Prop where
  written : Written w [4,9,19,40]
  grants : Run (code w) sequence
  rise : ¬ Step (code w) sequence
  live : Live (code w) 3 1 publicRow
  first : FirstFrom (code w) 2 3 1 4
  entries : ∀ P, R5ZFrontYReturn.Entries w P
  access : ∀ q n, n+1 < (code w).n → OpenAt (code w) q n
  ledger : ∀ K : ℕ → Invoice, Fee.Retained (priceBook (code w) K) (code w)
  old : DueOld (code w) 3 4
  unpaid : ∀ σ, ¬ Route (priceBook (code w) (Relative.cost σ (code w))) (code w) 3 4 ∧
    ¬ Supply σ (code w) 3 1 4
  impossible : ¬ Payments w

theorem denied : ∃ w, Rejected w := by
  obtain ⟨w,h,_,_,_,l,_,bad,_⟩ := R5ZFrontYReturn.public_counterexample
  obtain ⟨v,e,b,f,_,_,last,miss,_,_,_⟩ := Sample.negative
  obtain rfl : w = v := Subtype.ext (h.eq.trans e.symm)
  have n : (code w).n = 6 := by rw [code_n,len,e];rfl
  have r : Run (code w) sequence := by
    constructor
    intro i y k
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl <;>
      rw [record b _ (by decide +kernel)] <;> decide +kernel
  have s := relative h.input.first
  have o := code_order w
  have ord := r.ord s o
  exact ⟨_,h,r,fun t => t (by decide : 2 ≤ 3) (by omega),l,f,r.entries s o rfl,
    fun _ _ k => r.access s o k,all_kept s o b n f,⟨_,_,last,miss⟩,
    fun σ => ⟨no_route s o b n f ord σ,
      fun u => clash ⟨_,l.top.bit⟩ (public_end s o ord (r.pub s o (by decide) (by omega))) u f.over⟩,
    fun p => bad (retreat h p)⟩

open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine limit)

/-- The ordinary input is the payment table itself. This machine uses the
    packet reader without a preliminary protection or inflation pass. -/
def packet : Machine BTBMS.Forest Y :=
  ⟨bCodec,yCodec,readBT,writeY,fun J _ => 2*J.cols.tail.length+3⟩

theorem not_out (P : Machine BTBMS.Forest Y) (x : BTBMS.Forest) : ¬ Frontier.OutY P x [4,9,19,40] := by
  obtain ⟨w,h⟩ := denied
  rintro ⟨v,l,_,a⟩
  obtain rfl : w = v := Subtype.ext (h.written.eq.trans l.eq.symm)
  exact (by decide : 3 ≠ 2) (R5ZFrontYReturn.reduce_first h.written a h.first).1

set_option maxRecDepth 16000 in
theorem trace : Frontier.Trace bRun yRun packet table [4,9,19,40] ordinary trees := by
  refine ⟨actual.2,⟨[],?_⟩,wrote,?_⟩
  · rfl
  obtain ⟨_,h⟩ := denied
  obtain ⟨_,e,_,u⟩ := h.written.shape
  rw [e] at u ⊢;exact R5ZStableY.stable_iff.mpr u

set_option maxRecDepth 16000 in
theorem bit : bRun.stable table = true := by decide +kernel

theorem resolved : limit bRun yRun packet table = some [4,9,19,40] :=
  (Frontier.traces bit).mpr ⟨_,_,trace⟩

theorem outside : ¬ R5ZZoneBTRun.RealHead table := by
  intro h
  have t := h.1.1.1
  change false = true at t
  contradiction

theorem counterexample : ∃ J W l r, bRun.stable J = true ∧ Frontier.Trace bRun yRun packet J W l r ∧
    limit bRun yRun packet J = some W ∧ ¬ Frontier.OutY packet J W ∧
    (∃ v, Written v W) ∧ (∀ v, Written v W → ¬Payments v) := by
  obtain ⟨w,h⟩ := denied
  refine ⟨_,_,_,_,bit,trace,resolved,not_out _ _,⟨w,h.written⟩,?_⟩
  intro v a
  obtain rfl : w = v := Subtype.ext (h.written.eq.trans a.eq.symm)
  exact h.impossible

/-- The packet table lies outside both of these executable inflation ranges. -/
theorem no_inflate (x : BTBMS.Forest) : R5ZFullTowerBT.inflateHead x ≠ some table ∧
    R5ZSelfPassBT.inflateHead x ≠ some table := by
  rw [ne_eq,ne_eq,R5ZFullTowerBT.inverse_head,R5ZSelfPassBT.inverse_head,
    show R5ZFullTowerBT.deflateHead table = none by rfl,show R5ZSelfPassBT.deflateHead table = none by rfl]
  simp

open R5ZFullReadY (eventsAt actual_rows emit emit_eq)
open R5ZZoneYRun (fullHead)

set_option maxRecDepth 16000 in
theorem read_back : R5ZFullReadY.read [4,9,19,40] = none ∧
    R5ZSelfReadY.read [4,9,19,40] = some (reread true) ∧ reread true ≠ trees := by
  obtain ⟨w,e,b,_⟩ := Sample.negative
  have t (i : ℕ) : eventsAt (fullHead [4,9,19,40]) i = emit (Sample.grid false i) := by
    rw [show fullHead [4,9,19,40] = w.val from e.symm,actual_rows]
    symm;apply emit_eq;intro h j;rw [b];rfl
  rw [R5ZFullReadY.read,R5ZSelfReadY.read,show R5ZFullReadY.book (fullHead [4,9,19,40]) =
    [eventsAt (fullHead [4,9,19,40]) 3,eventsAt (fullHead [4,9,19,40]) 4,eventsAt (fullHead [4,9,19,40]) 5] by rfl,t,t,t]
  exact ⟨rfl,rfl,fun e => by cases e⟩

end FailureCase
end R5ZFrontPaySource
