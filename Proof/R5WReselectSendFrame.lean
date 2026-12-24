import R5WReselectSendCheck
import R5WReselectSendLedger
import R5WReselect
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectSend
open R5WReselect R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "H₀" => M.toHeadData
open R5WInternal R5WKeys R5WFreeze R5WBranches R5WModelReview
open Classical
local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)
local notation "T₀" => Setup.actual S₀ (view V g₀)
open R5WCrossStep (Below depth)
open R5WChanges (present Copy lookup used)
variable {x y f h : Old V} {z w s t v i j k r : Num V} {e u : Event Z₀}
open R5WCrossOpen (line gate numAt)
open R5WPool (level)
open R5WBlocks (Walk node)

structure Frame (z s v : Num V) : Prop where
  valid : R5WCrossStep.Valid R z
  src : R.left z = X.d i
  walk : Walk R (R.left z) v (depth R z)
  agree : ∀ j < depth R z, R5WCrossStep.tick R z j = node R v j
  wordEq : word R z = line R v (depth R z)
  baseEq : R5WBranches.base R z = level R v (depth R z)
  listed : Listed R (X.d i) (R5WBranches.base R z) s
  attached : Attached R s (R5WBranches.base R z) (word R z) s
  fl : R5WCrossStep.Follows R s v (depth R z)

variable {X} (a : Frame X (i := i) z s v)
include a

theorem Frame.lines (u : Num V) (l : u = z ∨ Below R u z) : get R s (phys R u) = head R u := by
  rcases l with rfl|l
  · exact a.attached.2.2 _ a.valid.2.1
  exact R5WCrossOpen.rows R a.walk a.agree a.attached a.fl l

theorem Frame.bound : phys R z < len R s := by
  rw [a.attached.1];exact R5WBlocks.shift_strict R _ a.valid.2.1

theorem Frame.bill (test : ∀ i, Check R D (X.d i)) (b : Frame X (i := j) w t r)
    (down : Below R w z) (l : k < len R (get R s (phys R z))) (p q : Num V) :
    Bill R D s t (phys R z) (phys R w) k p q := by
  let o := R.pair (R.pair (R.pair s t) (R.pair v (depth R z)))
    (R.pair (R.pair (depth R w) (col R z)) (R.pair (R.pair (col R w) k) (R.pair p q)))
  obtain ⟨n,u⟩ := R5WMixedRows.unbounded R X.names X.old X.fall (max o (X.t i))
  have h := test n (X.t i) ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).2)
  rw [show R5WMixedRows.terminal R _ _ = X.d i from (X.history.finish i).2] at h
  have m := h (R5WRebase.nonzero X.src X.fall i) o ((R5WBlocks.lt_next R).mpr (max_le_iff.mp u).1)
  simp only [Scan,o,R.left_pair,R.right_pair] at m
  have loc : (depth R w = depth R z ∧ col R w < col R z ∨
      depth R w < depth R z ∧ col R w ≤ gate R v (depth R w)) ∧
      word R w = line R v (depth R w) ∧ R5WBranches.base R w = level R v (depth R w) := by
    rcases down.2.2.2 with ⟨flat,lt,_⟩|deep
    · rw [flat.1];exact ⟨.inl ⟨rfl,lt⟩,flat.2.2.1.trans a.wordEq,flat.2.2.2.trans a.baseEq⟩
    obtain ⟨lo,u,l⟩ := R5WCrossOpen.prior_site R a.walk a.agree down deep
    exact ⟨.inr ⟨deep.1,lo⟩,u,l⟩
  have q := m (a.src ▸ a.walk) a.fl
  unfold numAt at q
  rw [← a.wordEq,← a.baseEq,← loc.2.1,← loc.2.2] at q
  have seen : Listed R (X.d i) (R5WBranches.base R w) t := by
    rw [← a.src,← down.2.2.1,b.src];exact b.listed
  exact q a.listed a.attached seen b.attached loc.1 a.valid.2.1 l
omit a

variable (X)
theorem frame (pick : pick₀ x) (ld : Load R H₀ x z f) : ∃ i s v, Frame X (i := i) z s v := by
  obtain ⟨val,i,_,src,_⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool pick ld
  obtain ⟨v,walk,agree,eq,base⟩ := R5WCrossStep.Valid.walk R val
  obtain ⟨s,ls,att,fl⟩ := R5WCrossStep.stack R (src.symm ▸ X.src.inspect i) walk
  rw [← eq,← base] at att
  rw [src,← base] at ls
  exact ⟨_,_,_,val,src,walk,agree,eq,base,ls,att,fl⟩
end
end R5WReselectSend
