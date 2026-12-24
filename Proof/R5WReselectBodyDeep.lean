import R5WReselectBodyRead
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WReselectBody
open R5WCrossOpen
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (m : R5WCrossStep.Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
include m first run
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
section
variable {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (book : R5WHistory.Book R H A Q d c) (old : Admissible H (OldInduction.old H ∘ d))
  (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (tested : ∀ i, R5WCrossOpen.Check R A (d i))
  {v p l : Num V}
include names src old fall book tested

include pool in
/-- 只有发送者必须在前层。孩子与当前母项可以同层。 -/
theorem deepPaid (pick : F.picked (view V g) F.first x) (chain : Chain H x t)
    (ld : Load R H t q h) (load : Load R H x z f) (step : Below R z w) (down : Below R q w)
    (deep : Deep R q w) (par : Parent R (head R w) R.zero (phys R z))
    (reply : Reply R (head R w) p) (lo : p < phys R z) (low : p < phys R q)
    (table : ∀ i ≤ phys R w, get R l i = i) :
    R5WRebase.PaidLT R A (loc R w) l (loc R q) l (R.S (phys R w)) := by
  obtain ⟨bare,second⟩ := reply.resolve_right (fun u => lo.ne (first_eq R u.2 par))
  obtain ⟨_,a,_,eq,_⟩ := layer_of m first run src pool pick load
  have source := step.2.2.1.symm.trans eq
  obtain ⟨v,wlk,agree,u,b⟩ := Valid.walk R down.2.1
  have inspect := src.inspect a
  obtain ⟨s,ls,att,fl⟩ := stack R (source.symm ▸ inspect) wlk
  have att' := att
  rw [← u,← b] at att'
  rw [source,← b] at ls
  have bound : phys R w < len R s := by rw [att'.1];exact shift_strict R _ down.2.1.2.1
  have simple := (src.simple a).simple ls bound
  have ok := ((inspect.layer ls).2 _ bound (base_le R _ _)).1.2.1
  have path' := path m first run pick chain ld load step down ok simple (fun _ => rows R wlk agree att' fl)
  obtain ⟨gate',y,e⟩ := prior_site R wlk agree down deep
  have left := point_eq R (v := v) u b
  have right := point_eq R (v := v) y e
  rw [source] at wlk
  have a := applies (names := names) src book old fall tested (i := depth R q) (j := col R w) (r := col R q)
    (l := phys R z) (p := p) s l wlk fl att deep.1 gate'
  rw [← show word R w = line R v (depth R w) from u,left.1,right.1,left.2,right.2] at a
  exact a down.2.1.2.1 par second bare low path' (fun i h => table _ h.le)

end
section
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

/-- 只取同一扩充执行中发送者与副本共有的日志。两边游标都读首切。 -/
theorem deepKey (pick : F.picked (view V g) F.first x) (load : Load R H x z f)
    (sel : F.picked (view V g) F.first t) (chain : Chain H x t)
    (ld : Load R H t q h) (live : Live F g y) (ly : Load R H y w h)
    (step : Below R z w) (down : Below R q w) (deep : Deep R q w)
    (par : Parent R (head R w) R.zero (phys R z)) (reply : Reply R (head R w) p) (lo : p < phys R z) :
    (F.raw F.first).key y < (F.raw F.first).key t := by
  obtain ⟨j,_,e,ent⟩ := issued m first live ly
  obtain rfl : j = p := reply_unique R e reply
  have low := (ld.1 _ _ ent).1
  obtain ⟨_,b,_,srcEq,_⟩ := layer_of m first run src pool sel ld
  obtain ⟨_,film,_,_,_,_,_,test⟩ := R5WTapes.checked names book old fall src.marked
  have colors := (R5WRebase.checked R names (R5WTapes.terminal book) old fall src.marked).2.2.2.1
  obtain ⟨l,_,_,idt⟩ := R5WRebase.identity R names (R5WRebase.append_of R names cert src old fall) w
  have bill := deepPaid m first run src pool book old fall (fun i => (test i).2.2.2.1)
    pick chain ld load step down deep par reply lo low idt
  have child := script m first run src pool film live ly down.2.1 (down.2.2.1.symm.trans srcEq) l (phys R w)
  have sender := script m first run src pool film (present run sel) ld down.1 srcEq l (phys R w)
  obtain ⟨a,upper⟩ := under m first run sel
  obtain ⟨i,zero⟩ := zero_slot m first run sel
  have sl : ∀ i b, Slot R H y i b ↔ Slot R H t i b := fun _ _ => (Load.slot R ly).trans (Load.slot R ld).symm
  have left : Transfer R H t a y (loc R w) :=
    ⟨by rw [address_eq R ly],by rw [address_eq R ly];exact down.2.1.2.1,
      ⟨_,(sl _ _).mpr zero⟩,fun _ _ v => .inl ((sl _ _).mp v)⟩
  have right : Transfer R H t a t (loc R q) :=
    ⟨by rw [address_eq R ld],by rw [address_eq R ld];exact down.1.2.1,
      ⟨_,zero⟩,fun _ _ v => .inl v⟩
  have le : limit R H t ≤ phys R w := by rw [R5WRebase.limit,address_eq R ld];exact (Below.lt R down).le
  obtain ⟨_,sc⟩ := scale m first run sel upper le idt
  have ls := spelling left sc child
  have rs := spelling right sc sender
  have inc := left.inc right sc sc
  have cols := R5WRebase.columns_of_printed R colors inc ls.body rs.body ord
  have v := cols.open_key R full read (R5WRebase.Spelling.roots R full colors inc ls rs) left.real right.real
  rw [left.atSite,right.atSite] at v
  rw [m.table]
  exact v.mp bill
end
end
end R5WReselectBody
