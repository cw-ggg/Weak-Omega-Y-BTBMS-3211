import R5ZSelfReadY
import R5ZSelfPassBTChecks
import R5ZSelfPacketBT
import R5ZFrontPaySourceTower
import R5ZFrontRetreatChecks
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

open R5ZStableScanY (YTree YPacket empty up)
def feeZero : YPacket := .mk [.mk (.even ⟨0,by decide⟩ (R5ZTipCompress.YSide.encode [1,2,4]) []) empty] []

def reread (late : Bool) : List YTree :=
  let last : YTree := .mk (.odd 2 (if late then [(2,up (1,0)),(2,empty)] else [(2,empty)]) []) empty
  let mid : YTree := .mk (.odd 1 [(1,feeZero),(0,if late then up (1,0) else empty)] [last]) empty
  [.mk (.odd 0 [(0,feeZero),(0,empty)] [mid]) empty]

namespace Example
open R5ZStableScanY (YTree empty up)
open R5ZFullRealY (render writeY)
local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

def trees : List YTree :=
  let last : YTree := .mk (.odd 2 [(2,empty)] []) empty
  let mid : YTree := .mk (.odd 1 [(1,empty),(0,empty)] [last]) empty
  [.mk (.odd 0 [(0,up (0,1)),(0,empty)] [mid]) empty]

def sequence : ℕ → Grant := fun i => if i = 2 then .own 1 else if i = 3 then .back 1 else .back 0

set_option maxRecDepth 16000 in
theorem emitted : render trees = some (body 3 sequence) := by decide +kernel

set_option maxRecDepth 16000 in
theorem wrote : writeY trees = some [4,9,19,35] := by
  have e := emitted
  unfold render at e
  simp only [writeY,R5ZFullRealY.writeBudget,e,R5ZFullWriteY.digits_eq];decide +kernel

open R5ZStableScanY (Y one bCodec yCodec back go)
open R5ZTipStruct (resolveTrees Tree Packet)
open R5ZFullReadY (vacuum)

def ordinary : List (Tree BTBMS.Forest) :=
  let tail : Tree BTBMS.Forest := .mk (.odd 2 [(2,vacuum)] []) vacuum
  let mid : Tree BTBMS.Forest := .mk (.odd 1 [(1,vacuum),(0,vacuum)] [tail]) vacuum
  [.mk (.odd 0 [(0,.mk [] one),(0,vacuum)] [mid]) vacuum]

set_option maxRecDepth 16000 in
theorem swap (g : BTBMS.Forest → Option Y) (x : BTBMS.Forest) :
    resolveTrees bCodec yCodec (back g) x 9 ordinary = some ([],trees) := by rfl

open R5ZSelfPacketBT (readBT writeBT)
def table : BTBMS.Forest := R5Z.PhysBT.forest [[],[(0,R5ZSelfPacketBT.I 1),(0,.empty)],
  [(1,.empty),(1,.empty),(1,.empty),(0,.empty)],[(2,.empty),(2,.empty),(2,.empty)]]

theorem actual : writeBT 3 ordinary = some table ∧ readBT table = some ordinary := by
  exact ⟨rfl,rfl⟩

theorem convert_table (g : BTBMS.Forest → Option Y) (x : BTBMS.Forest) :
    ((readBT table).bind (resolveTrees bCodec yCodec (back g) x 9)).bind
      (fun result => writeY result.2) = some [4,9,19,35] := by
  rw [actual.2,Option.bind_some,swap,Option.bind_some];exact wrote

open Cert

theorem settled : ∃ w, Settled w [4,9,19,35] ∧ Live (code w) 3 1 publicRow ∧
    records (code w) 5 ≠ (records (code w) 4).map (moved 3 1) ∧
    DueOld (code w) 3 4 ∧ ∀ σ, Supply σ (code w) 3 1 4 ∧
      Route (priceBook (code w) (Relative.cost σ (code w))) (code w) 3 4 := by
  obtain ⟨w,e,b⟩ := Check.real
  have h : Written w [4,9,19,35] := by
    refine ⟨e,R5ZFrontGate.syntax_iff.mpr ⟨⟨by decide,?_⟩,?_⟩⟩
    · simp only [Outer.Y.good];decide +kernel
    intro m l i
    rw [show Letter.SupportY.scan [4,9,19,35] = [] by decide +kernel] at i
    contradiction
  have n : (code w).n = 6 := by rw [code_n,len,e];rfl
  have r : Run (code w) sequence := by
    constructor
    intro i l k
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl <;>
      rw [record b _ (by decide +kernel)] <;> decide +kernel
  have t : Step (code w) sequence := by
    intro i l k
    rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
    · exact True.intro
    exact Nat.zero_le _
  have u := Check.live b
  have s := relative h.input.first
  have o := code_order w
  have p : PeakLate (code w) 3 4 3 publicRow := by
    refine ⟨le_rfl,direct_paid u.top.bit,?_⟩
    intro j g l v
    have := Table.lt v
    obtain rfl : j = 3 := by omega
    exact u.top.high v
  have l : LastPaid (code w) 3 2 Sample.highRow := by
    have a : SlotMax (code w) 3 2 Sample.highRow := by
      have k : RecAt (col (code w) 3) Sample.highRow 2 := (has (entry 2 Sample.highRow)).mp
        (by rw [r.rows (i:=2) (by decide) (by omega)];exact .head _)
      exact ⟨k.bit,fun ⦃_⦄ y => k.top y⟩
    exact one_end a (r.rows (by decide) (by omega))
  have trim : Trim (code w) 3 1 4 := back_trim (by decide) le_rfl (by decide : 0 ≤ 1)
    (r.rows (by decide) (by omega)) (r.rows (by decide) (by omega))
  refine ⟨_,r.settled h t,u,?_,⟨_,_,l,fun v => (by decide : ¬Sample.highRow ≤ publicRow)
    (u.top.high v)⟩,fun σ => ⟨r.paid s o (Failure.start o u.last.eq.symm) trim (by decide)
      (by omega) σ,r.transfer s o t u.last p l (by decide) σ⟩⟩
  rw [record b 5 (by decide +kernel),record b 4 (by decide +kernel)];decide +kernel

/-- The packet table lies outside both of these executable inflation ranges. -/
theorem no_inflate (x : BTBMS.Forest) : R5ZFullTowerBT.inflateHead x ≠ some table ∧
    R5ZSelfPassBT.inflateHead x ≠ some table := by
  rw [ne_eq,ne_eq,R5ZFullTowerBT.inverse_head,R5ZSelfPassBT.inverse_head,
    show R5ZFullTowerBT.deflateHead table = none by rfl,show R5ZSelfPassBT.deflateHead table = none by rfl]
  simp

open R5ZFullReadY (eventsAt actual_rows emit emit_eq)
open R5ZZoneYRun (fullHead)

set_option maxRecDepth 16000 in
theorem read_back : R5ZFullReadY.read [4,9,19,35] = none ∧
    R5ZSelfReadY.read [4,9,19,35] = some (reread false) ∧ reread false ≠ trees := by
  obtain ⟨w,e,b⟩ := Check.real
  have t (i : ℕ) : eventsAt (fullHead [4,9,19,35]) i = emit (Check.table i) := by
    rw [show fullHead [4,9,19,35] = w.val from e.symm,actual_rows]
    symm;apply emit_eq;intro h j;rw [b];rfl
  rw [R5ZFullReadY.read,R5ZSelfReadY.read,show R5ZFullReadY.book (fullHead [4,9,19,35]) =
    [eventsAt (fullHead [4,9,19,35]) 3,eventsAt (fullHead [4,9,19,35]) 4,eventsAt (fullHead [4,9,19,35]) 5] by rfl,t,t,t]
  exact ⟨rfl,rfl,fun e => by cases e⟩

end Example
end R5ZFrontPaySource
