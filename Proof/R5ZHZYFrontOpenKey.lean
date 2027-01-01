import R5ZHZYFrontOpenScript
/-! 从 R5WCrossOpenKey 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossOpen R5WCrossStep
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (F : Start R names ad keys)
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (Transfer spelling)
open R5WChanges (Live present)
open R5WRebase (limit)
variable {Y L : Type} [LinearOrder Y] [LinearOrder L] {T : R5KProgram.BitTest (good k)}
  {ord : R5WKeys.TextOrder R H Y} {parts : R5WKeys.Parts H Y L}
  (full : R5WKeys.Complete R ord parts) (read : R5WKeys.Reads R parts keys)
  {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (cert : Certified A T) (book : R5WHistory.Book R H A (R5WCrossOpen.checks A Q) d c)
  (old : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
  {p : Num V}
include src pool full read cert book old fall

/-- 只取初切扩充池中发送者与副本共有的日志。两边游标都读首切。 -/
theorem key_lt (pick : F.pick x) (load : Load R H x z f)
    (sel : F.pick t) (chain : Chain H x t)
    (ld : Load R H t q h) (live : F.live y) (ly : Load R H y w h)
    (step : Below R z w) (down : Below R q w) (high : phys R z < R5WBranches.base R w)
    (par : Parent R (head R w) R.zero (phys R z)) (reply : Reply R (head R w) p) (lo : p < phys R z) :
    (F.raw).key y < (F.raw).key t := by
  obtain ⟨j,_,e,ent⟩ := F.issued live ly
  obtain rfl : j = p := reply_unique R e reply
  have low := (ld.1 _ _ ent).1
  obtain ⟨_,b,_,srcEq,_⟩ := F.layer_of src pool sel ld
  obtain ⟨_,film,_,_,_,_,_,test⟩ := R5WTapes.checked names book old fall src.marked
  have colors := (R5WRebase.checked R names (R5WTapes.terminal book) old fall src.marked).2.2.2.1
  obtain ⟨l,_,_,idt⟩ := R5WRebase.identity R names (R5WRebase.append_of R names cert src old fall) w
  have bill := F.paid src pool book old fall (fun i => (test i).2.2.2.1)
    pick chain ld load step down high par reply lo low idt
  have child := F.script src pool film live ly down.2.1 (down.2.2.1.symm.trans srcEq) l (phys R w)
  have sender := F.script src pool film (F.present sel) ld down.1 srcEq l (phys R w)
  obtain ⟨a,upper⟩ := F.under sel
  obtain ⟨i,zero⟩ := F.zero_slot sel
  have sl : ∀ i b, Slot R H y i b ↔ Slot R H t i b := fun _ _ => (Load.slot R ly).trans (Load.slot R ld).symm
  have left : Transfer R H t a y (loc R w) :=
    ⟨by rw [address_eq R ly],by rw [address_eq R ly];exact down.2.1.2.1,
      ⟨_,(sl _ _).mpr zero⟩,fun _ _ v => .inl ((sl _ _).mp v)⟩
  have right : Transfer R H t a t (loc R q) :=
    ⟨by rw [address_eq R ld],by rw [address_eq R ld];exact down.1.2.1,
      ⟨_,zero⟩,fun _ _ v => .inl v⟩
  have le : limit R H t ≤ phys R w := by rw [R5WRebase.limit,address_eq R ld];exact (Below.lt R down).le
  obtain ⟨_,sc⟩ := F.scale sel upper le idt
  have ls := spelling left sc child
  have rs := spelling right sc sender
  have inc := left.inc right sc sc
  have cols := R5WRebase.columns_of_printed R colors inc ls.body rs.body ord
  have v := cols.open_key R full read (R5WRebase.Spelling.roots R full colors inc ls rs) left.real right.real
  rw [left.atSite,right.atSite] at v
  exact v.mp bill
end
end R5ZHZYFront.Start
