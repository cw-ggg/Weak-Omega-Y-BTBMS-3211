import R5ZFrontYEntriesRun
import R5ZFeeRelativeInner

/-! Concrete finite pass with a nonempty retained body. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 23000
namespace R5ZFrontYEntries.Checks
open R5Z R5Z.Outer R5ZZoneYRun R5ZFrontYReturn
open R5Z.Cantor R5ZTipStruct
open R5ZStableScanY (bCodec yCodec empty up two one)
open R5ZStableEntryY (symbol_eq)
open R5ZHeadWF (yFace)
open R5ZRenameBT (least)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5ZFrontYEntries.Write
open BTBMS (Forest)
open Weak (Word)

def inner : Word := [4,10,35,60,63]
def outer : Word := [4,11,19,31,62,93,102]
def child : TreeY := .mk (.even two (R5ZTipCompress.YSide.encode [1,2,4,10,35,60,63]) []) empty
def tree : TreeY := .mk (.odd 0 [(0,up (2,1))] [child]) empty

def sourceTree : Tree Forest :=
  let e : Packet Forest := .mk [] .empty
  let p : Packet Forest := .mk (List.replicate 2 (.mk .dual e)) one
  .mk (.odd 0 [(0,p)] [.mk (.even two (R5ZTipCompress.BT.frame.body least) []) e]) e

def pass : Pass Forest Word := ⟨Codec.forests.changeSmall Codec.words,fun _ => some inner⟩

theorem moved : resolveTrees bCodec yCodec pass least 5 [sourceTree] = some ([(least,inner)],[tree]) := by
  rfl

theorem fin : yFace.Fin inner := by
  obtain ⟨t,a,_,u,_⟩ := R5Z.Fee.Pieces.Forest.Relative.Cert.inner_grid
  refine ⟨⟨⟨⟨_,rfl,by decide⟩,t,a,u⟩,_,rfl,by intro i m;simp at m;omega⟩,?_⟩
  intro x h
  change x ∈ supportLeaves inner at h
  rw [show supportLeaves inner = [] by decide +kernel] at h;contradiction

open R5Z.Fee.Pieces.Forest.Relative
noncomputable def body : Rows := (List.range' 3 4).map fun i =>
  (Cert.symbol Cert.smaller i).map (Outer.moved 2 2)

noncomputable def rows : Rows := (List.range' 3 6).map (Cert.symbol (Cert.table true))

theorem emitted : roots 1 3 [tree] = some rows := by
  obtain ⟨t,a,_,_,j⟩ := Cert.inner_grid
  have eq : shift 4 inner = body := by
    rw [show 4 = 2+2 from rfl,shift_eq (t:=t) (f:=inner) a,forecast,after,code_n,len,a,List.map_map]
    change (List.range' 3 4).map _ = _
    apply List.map_congr_left
    intro i h;rw [Function.comp_apply,j _ (by have := List.mem_range'_1.mp h;omega)]
  have h : roots 1 3 [tree] = some ([entry 2 (Cert.single 2 3)] :: start 3 3 :: shift 4 inner) := by rfl
  rw [h,eq];decide +kernel

theorem read_back : readRows outer = rows := by
  obtain ⟨s,h,_,_,p⟩ := Cert.actual_grid true
  rw [read_eq (t:=s) (f:=outer) h,after,code_n,len,h]
  change (List.range' 3 6).map _ = _
  exact List.map_congr_left (fun i y => p i (by have := List.mem_range'_1.mp y;omega))

theorem decoded : (R5ZFullWriteY.fill rows).map (fun g => (LetterRun.decode g).drop 2) = some outer := by
  simp only [R5ZFullWriteY.digits_eq]
  decide +kernel

theorem wrote : write 1 [tree] = some outer := by
  obtain ⟨g,f,a⟩ := Option.map_eq_some_iff.mp decoded
  simp only [write,emitted,Option.bind_eq_bind,Option.bind_some,f,a,read_back,if_true]

open R5Z.Failure R5Z.Fee R5Z.OY R5ZFrontGate

theorem nonempty : ∃ s : Expr, Written s outer ∧ Entries s (Used [(least,inner)]) ∧
    LastReturn (code s) 2 4 ∧ SlotMax (code s) 4 2 secondRow ∧
    ¬ Written.LowEnd (code s) 4 5 ∧ ∀ j, ¬ (code s).Over 2 2 j := by
  obtain ⟨s,h,g,_,_⟩ := Cert.actual_grid true
  have w : Written s outer := by
    refine ⟨h,syntax_iff.mpr ⟨Cert.stable,?_⟩⟩
    intro m l i
    rw [show Letter.SupportY.scan [4,11,19,31,62,93,102] = [] by decide +kernel] at i
    contradiction
  have e := Write.finite (key:=Tip.k) (fuel:=2) moved (by
    rintro f ⟨u,i⟩;obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp i);exact fin) w wrote
  have top : SlotMax (code s) 4 2 secondRow := by
    have a : ∀ v ∈ Cert.table true 4, v.2 = 2 → v.1 ≤ secondRow := by decide +kernel
    exact ⟨by rw [g,Cert.bit];decide +kernel,fun ⦃b⦄ y => a (b,2) (by rw [g] at y;exact y) rfl⟩
  have l : LastReturn (code s) 2 4 := by
    refine ⟨by decide,(root (Fee.relative w.input.first) (code_order _) top.bit).symm,?_⟩
    intro i a b c
    obtain rfl : i = 3 := by omega
    have p : (code s) publicRow 2 3 := by rw [g,Cert.bit];decide +kernel
    exact public_lt.not_ge (top.high ((c (by decide : 2 < 3)).mpr p))
  have ne : ¬ Written.LowEnd (code s) 4 5 := fun a => first_lt.not_ge
    ((a (by rw [g,Cert.bit];decide +kernel : (code s) secondRow 4 5)).2 rfl)
  refine ⟨s,w,e,l,top,ne,?_⟩
  obtain ⟨f,⟨u,i⟩,t,tv,v⟩ := (e 2 l top (ceiling (Fee.relative w.input.first) (code_order _) l top)).resolve_left ne
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp i)
  exact (anchor_iff w top.bit tv fin.1.1.1 v).mpr (by decide +kernel)

/-- The second child is attached to the preceding D₁ by a single L, while
    its second-row parent retains the original index 3. -/
theorem low_chain : kids 3 2 3 4
    [.mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) []) (.mk [R5ZStableScanY.evenTree] [])] =
      some [[entry 3 secondRow],[entry 4 ground,entry 3 secondRow]] ∧
    Edge 4 [entry 4 ground,entry 3 secondRow] := by
  exact ⟨rfl,Edge.child (by intro a i;obtain rfl := List.mem_singleton.mp i;exact Nat.lt_succ_self _)⟩
end R5ZFrontYEntries.Checks

namespace R5ZFrontYEntries.Checks
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Frontier (Trace Sight Trees First Reading)
open R5ZHeadWF (yFace bFace)
open R5ZTipDepth (Machine)
open Weak (Word)
open BTBMS (Forest)
open R5ZFrontYReturn
open OmegaY.Expansion.Dynamics (Expr)
variable {P : Machine Word Forest} {Q : Machine Forest Word} {x : Forest} {H : Word}
    {U : Word → Prop} {V : Forest → Prop} {s : Expr} {xs : Trees Forest} {ts : Trees Word}
    (o : Sight P Q U V) (j : First (bRun.Level bFace 0) V x)
    (r : Reading bRun yRun bFace yFace B Y Q x H xs ts) (w : Written s H)
include o j r w

example (l : Plan s ts Q.dst (level Q x) 3) (u : Tracks bFace yFace x H) (a : Retreat s) :
    Frontier.Pending yRun yFace U H :=
  pending_requested o.pair.flip j (o.right _ (.inr j)) u w (entries o j r w l) a

example (n : ℕ) (c : Q.dst = R5ZStableScanY.yCodec) (p : Q.write = Write.write n) :
    Entries s (Requested Q x) :=
  Write.entries o.pair j (o.right _ (.inr j)) r.trace w (key:=R5ZTipStruct.Tip.k) (fuel:=2) c
    (by rw [←p];exact r.trace.write)
end R5ZFrontYEntries.Checks
