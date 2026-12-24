import R5WReselectStop
import R5WCrossOpenScript
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselect.Paid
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
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "S₁" => full X d
local notation "read₀" => readable X d
local notation "w₀" => covers X d
local notation "H₀" => M.toHeadData
open R5WInternal R5WKeys R5WFreeze R5WBranches R5WModelReview
open Classical
local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)
local notation "T₀" => Setup.actual S₀ (view V g₀)
variable {x : Old V} {z : Num V} {f : Old V}

/-- 相邻两切的比较只看后切成员。这些记录一定在该次付价首切入选。 -/
def retained (e : Event Z₀) := { (T₀ e) with member := fun x => (T₀ e).member x ∧ pick₀ x }

theorem read (p : pick₀ x) : R5WPrices.Reads R D (R5WPrices.col R H₀ x) (X.P.height x) (lengthAt R H₀ x) := by
  have v := R5WCrossStep.old_price ma ph run₀ X.src X.pool X.profile X.cert p
  exact R5WPrices.read X.sound X.top v.ordered v.logged

theorem row (p : pick₀ x) (load : Load R H₀ x z f) : R5WKeys.Row R D H₀ x z := by
  obtain ⟨val,j,s,eq,ls,att,lines⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool p load
  obtain ⟨u,v,_,a,b⟩ := R5WCrossStep.Valid.walk R val
  rw [eq] at v
  have ok := X.cert R _ (X.src.marked j).1
  have t := R5WKeys.walk_at R ok v
  rw [← a,← b] at t
  have w := ok.2.2 _ t.1 _ t.2.1 t _ val.2.1
  have l (i) (e : R.S i < len R (head R z)) :=
    (w i (((R5WBlocks.lt_next R).mpr le_rfl).trans e)).2 e
  refine ⟨?_,fun i _ e => le_of_not_gt (fun r => l i e (.inl r)),fun i _ e q r => l i e (.inr ⟨q.symm,r⟩)⟩
  intro i lo hi
  have lt : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have layer := (((X.src.inspect j).layer ls).2 _ lt (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ val.2.1
  obtain ⟨k,kl,h,_,_,reg,_⟩ := layer.2.2 i (by rw [atZ];exact hi)
  rw [atZ] at h reg
  have old : Prior R s (phys R z) (phys R z) k := by
    apply reg
    by_cases t : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos t] at lo;exact .inl ((R5WBlocks.next R).mp lo)
    exact .inr t
  obtain ⟨b,e⟩ := R5WCrossStep.prior ma ph run₀ X.src X.pool (R5WChanges.present run₀ p) load lines
    ((X.src.simple j).simple ls lt) layer.2.1 kl le_rfl old
  exact ⟨k,b,h,e⟩

theorem bound (x : Old V) : X.rows.len x ≤ lengthAt R H₀ x := by
  change (if R5WChart.pickedAt X.pre (execute M X.pre).choose x then (rows R X.names).len x
    else (rows R X.names).clear x) ≤ _
  split
  · exact le_rfl
  apply le_of_not_gt
  intro e
  have w := (num_order X.names _ _ R.less).mpr e
  have bound := (rows R X.names).le x
  letI := numOrder M.toHeadData
  exact bound.not_gt w

theorem valid : R5WKeys.Valid R scan₀ X.P (retained X d) := by
  have getRow (x) (a : pick₀ x) : ∃ z f, Load R H₀ x z f ∧ (scan₀).cut (R5WChart.first Z₀) x = start R z := by
    have live := R5WChanges.present run₀ a
    obtain ⟨z,f,ld⟩ := R5WCrossStep.loaded ma ph live
    obtain ⟨_,_,rep,_⟩ := R5WCrossOpen.issued ma ph live ld
    exact ⟨_,_,ld,(ph).first _ _ _ ld _ rep⟩
  refine ⟨fun _ _ _ => bound X _,?_,?_⟩
  · intro t x mem l
    obtain ⟨z,f,ld,eq⟩ := getRow x mem.2
    rw [lengthAt,address_eq R ld] at l
    have e : (scan₀).cut (R5WChart.first Z₀) x ≤ (scan₀).cut t x := le_of_not_gt fun b => by
      have w := (num_order X.names _ _ R.less).mpr b
      have mono := (scan₀).mono x (R5WChart.bottom _ t)
      letI := numOrder H₀
      exact mono.not_gt w
    obtain ⟨c,q,_⟩ := logged ld (row X d mem.2 ld) (eq ▸ e) l
    exact ⟨c,q⟩
  intro t x mem i e l
  obtain ⟨z,f,ld,eq⟩ := getRow x mem.2
  have q := read X d mem.2
  rw [lengthAt,R5WPrices.col,address_eq R ld] at q
  rw [lengthAt,address_eq R ld] at l
  exact row_order ld (row X d mem.2 ld) (R5WCrossStep.ordered ma ph run₀ mem.2) q (eq ▸ e) l

def panel : R5WChanges.Panel R scan₀ (retained X d) X.A X.B where
  names := X.names
  cell := R5WKeys.cell R H₀ X.P.height
  body := X.P.body
  live t x h i l := (R5WKeys.live ..).mpr (l.trans_le ((valid X d).len t x h))
  order t x h i l hi := by
    unfold R5WKeys.cell
    rw [if_pos (hi.trans_le ((valid X d).len t x h))]
    split
    · rename_i r; exact WithBot.coe_le_coe.mpr ((valid X d).decrease _ _ h _ l r)
    exact bot_le
  name t x h := R5WKeys.label_at R _ ((valid X d).read t x h)
  key t x y _ _ := X.read.compare ..
end
end R5WReselect.Paid
