import R5WTerminal
import R5WRespellBare

/- 同一次执行中，用改址记录的登记表读回原记录的抬高全文。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WRespell
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WRender
open R5WChanges (Live same_step Copy Render)
open R5WHistory (Listed Attached)
noncomputable section
variable {U X K I : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder I] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n (WithBot K) (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V (WithBot K)}
  {g : U} {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  {ord : R5WKeys.TextOrder R H I} (scale : Scale R ord K)
  (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
  (law : Laws R A) (sound : R5WKeys.Sound R A) (raised : Shifts R) (seen : Inspected R d)
  (bare : ∀ s t i, BareKeep R s t i)
include value m first run src pool law sound raised seen bare

theorem runs : R5WTerminal.Runs R F g d := by
  intro b t y r z w p h x v f _ _ _ _ chosen load st step smaller _ _ copy live i s ls att empty
  have same : R5WChanges.same R z w := ⟨(same_step st).1.symm.trans (same_step step).1,
    (same_step st).2.symm.trans (same_step step).2⟩
  have lt : phys R z < phys R w := by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from same.2];exact R5WBlocks.shift_strict R _ smaller
  have ly := R5WTerminal.load_copy load copy lt (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)
  have old : Live F g t := R5WChanges.present run chosen
  have lz : Listed R (d i) (base R z) s := by rw [same.2];exact ls
  have az : Attached R s (base R z) (word R z) s := by rw [same.2,same.1];exact att
  have sz := (R5WChanges.layer_of m first run src pool old load).1
  have sw := (R5WChanges.layer_of m first run src pool live ly).1
  have atW : get R s (phys R w) = head R w := att.2.2 _ sw
  have atZ : get R s (phys R z) = head R z := az.2.2 _ sz
  have positive : R.zero < len R (get R s (phys R w)) := by
    rw [atW];exact (R5WBlocks.zero_le R _).trans_lt (step.2.2.2.2.resolve_right (fun e => e.1 empty)).2.1
  have eq := bare s (phys R w) (phys R z) positive (by rw [atW];exact empty)
  have startZ : cursor R (get R s (phys R z)) = start R z := by
    rw [atZ,cursor,R5WFreeze.start];split <;> rfl
  have left : R5WChanges.child R s (phys R w) R.zero = entire R s (phys R w) (start R w) := by
    rw [R5WFreeze.start,if_pos empty];rfl
  have right : R5WChanges.mother R s (phys R w) R.zero (phys R z) = entire R s (phys R z) (start R z) := by
    rw [R5WChanges.mother,eq,startZ]
  have ey : originAt R H y = phys R w := by rw [originAt,address_eq R ly]
  have et : originAt R H t = phys R z := by rw [originAt,address_eq R load]
  have cp : Copy R H y t (originAt R H t) := fun _ _ _ => (Load.slot R load).trans (Load.slot R ly).symm
  have strict : StrictMonoOn (R5WChanges.lookup R H y) (R5WChanges.used R H y) :=
    (R5WChanges.book m first run live ly).strict
  let c := code law sound strict scale names
  refine ⟨(ey ▸ c : Render R H (WithBot K) y (phys R w)),?_⟩
  dsimp only
  intro _
  rw [left,R5WChanges.raised,right,R5WTerminal.First,R5WRebase.actual_key m,R5WRebase.actual_key m,
    m.first,first.first _ _ _ ly _ step.2.2.2.2,first.first _ _ _ load _ st.2.2.2.2,value,value]
  obtain ⟨vl,pl⟩ := residual m first run src pool seen live ly ls att le_rfl
  obtain ⟨vr,pr⟩ := residual m first run src pool seen old load lz az le_rfl
  have mov : Raised R (originAt R H t) (originAt R H y) (entire R s (phys R z) (start R z))
      (liftTo R (phys R z) (phys R w) (entire R s (phys R z) (start R z))) := by
    rw [et,ey];exact raised _ _ _ lt.le
  have a := reindex ey (image law sound ly (x := y) (fun _ _ _ => Iff.rfl) vl pl (self_raised R _ _)
    (cap m first run src pool live ly ls att) strict scale names)
  have b := reindex ey (image law sound load cp vr pr mov (cap m first run src pool old load lz az) strict scale names)
  exact ⟨a.1,a.2,b⟩
end
end R5WRespell
