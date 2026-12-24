import R5WRebaseRows
import R5WChangesBook

/-! Genuine retained issues yield physical rows. A syntactically valid Load alone
would not imply a certified layer. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WCode R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present)
noncomputable section
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x q : Old V} {a : O H} {m : Nat} {A : Decoder m} {d : Num V → Num V}

variable (matchF : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ j, R5WBlocks.member H R d (u j))
  (fall : ∀ i j, i < j → Earlier R (d j) (d i))
include src fall in
theorem nonzero (j : Num V) : d j ≠ R.zero := by
  have e := fall j (R.S j) ((R5WBlocks.lt_next R).mpr le_rfl)
  apply e (fun _ b => b ≠ R.zero) (fun _ b => (b.eq (R.M.K R.zero)).neg)
  rintro _ _ b h ⟨i,l,_⟩ eq
  have low := (src.marked j).2.1.1 b h
  exact (R5WBlocks.zero_le R i).not_gt ((l.trans_le low.1).trans_eq eq)

include matchF first run src pool fall

theorem covered_live (h : Live F g x) : Covered R d (address R H x) := by
  have mem := ((F.bottom_mem _ x).mp h).1
  rw [matchF.table] at mem
  obtain ⟨_,_,_,c⟩ := mem
  obtain ⟨_,_,_,_,l,_⟩ := Child.read R c
  obtain ⟨b,j,w⟩ := R5WChanges.layer_of matchF first run src pool h l
  rw [address_eq R l]
  exact ⟨b,j,nonzero src fall j,w⟩

theorem retained {e : R5WChart.Event P} (keep : F.kept (view V g) a e) (issue : Issued H a q)
    (h : Mother H q x) : Covered R d (address R H x) := by
  have k := R5WChanges.retained run keep (F.bottom e)
  have p := R5WChanges.enrolled run k ⟨q,issue,h⟩
  exact covered_live matchF first run src pool fall (present run p.1)
end
end R5WRebase
