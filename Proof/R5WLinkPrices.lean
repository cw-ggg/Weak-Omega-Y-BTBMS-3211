import R5WLinkPricesRead
import R5WLinkPricesSpent
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WLinkPrices
open R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WChanges R5WFreeze R5WLogic Classical
open R5WChart (grid Event Groups Rows middle)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B] [LinearOrder K]
  {F : Alphabet A C} {u : Num V → Old V} {M : Thin.Model true (n+1) V}
  {Q : Raw (Tests V)} {names : BareRun.Named M.toHeadData} {ad : Admissible M.toHeadData u}
  {k : Keys V K} {p : Ranking M.toHeadData}
  {h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q}
  {J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V)}
  {adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData}
  {P : R5WKeys.Parts M.toHeadData A B}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {a : Audit R D P F (selected R names ad k p h J adm)} (c : Archive a L)
  (price : ∀ i, R5WLogic.Prices (L i))

local notation "Y" => selected R names ad k p h J adm
local notation "S" => setup R names ad k p h J adm c.groups price
local notation "T" => Setup.actual (S) (view V (Exists.choose (execute M (S))))
local notation "L₀" => c.groups.scan (grid M) price
local notation "H₀" => M.toHeadData
open R5WInternal R5WBranches R5WPool
local notation "mat" => R5WFreeze.same R names ad k p h J adm c.groups price
local notation "ph" => R5WFreeze.first R names ad k p h J adm c.groups price

variable {d : Num V → Num V} {b : R5WKeys.TextOrder R M.toHeadData A}
  (ok : R5WKeys.Checked R D) (laws : R5WRender.Laws R D) (top : R5WKeys.Complete R b P)
  (bare : F.cap 0 = R5WKeys.bare R b)
  (support : ∀ x, Live (setup R names ad k p h J adm c.groups price)
    (execute M (setup R names ad k p h J adm c.groups price)).choose x → Support R M.toHeadData x)

include ok laws top support

theorem reads (e : Event (c.groups.source price)) (x : Old V) (mx : (T e).member x) :
    Reads R D (R5WPrices.col R (H₀) x) (P.height x) (R5WKeys.lengthAt R (H₀) x) := by
  have live := R5WFreeze.earlier (S) (execute M (S)).choose_spec.1 mx
  have mem := (((S).bottom_mem _ x).mp live).1
  rw [(mat).table] at mem
  obtain ⟨_,_,_,child⟩ := mem
  obtain ⟨_,_,_,_,load,_⟩ := Child.read R child
  exact row (book mat ph (execute M (S)).choose_spec.1 live load).strict ok.sound laws top (support _ live)

include bare

theorem cursors (check : ∀ j, Check R D (d j)) (rules : ∀ i t v, Rule R i t v)
    (boundary : ∀ j, Boundary R (d j)) : R5WRender.Cursors R (L₀) (T) d := by
  intro e x mx z f load j s seen attach i il due next _ y lt rec my r
  obtain ⟨w,g,loadY,sw,rfl,cp⟩ := rec
  have live := R5WFreeze.earlier (S) (execute M (S)).choose_spec.1 mx
  have mem := (((S).bottom_mem _ x).mp live).1
  rw [(mat).table] at mem
  obtain ⟨_,_,_,child⟩ := mem
  obtain ⟨_,_,_,step,ld,_⟩ := Child.read R child
  have zh : R5WBranches.col R z < len R (R5WBranches.word R z) := by
    rw [← (Load.unique R ld load).1,← (same_step step).1];exact step.2.1
  have ix : phys R z < len R s := by rw [attach.1];exact R5WBlocks.shift_strict R _ zh
  have atZ : get R s (phys R z) = head R z := attach.2.2 _ zh
  have atW : get R s (phys R w) = head R w := by
    unfold phys R5WPool.number head
    rw [show R5WPool.bottom R (loc R w) = R5WBranches.base R z from sw.2,sw.1]
    exact attach.2.2 _ ((actual_lt sw lt).trans zh)
  have hi : i < len R (get R s (phys R z)) := by rwa [atZ]
  by_cases h : r < len R (get R s (phys R w))
  case neg =>
    have cut := (Boundary.read R (boundary j) seen ix hi lt).1.1
    rw [atW] at h cut
    refine iff_of_false (fun q => h ?_) (fun l => h (l.trans_le cut))
    have l := ((R5WKeys.num_order names _ _ R.less).mp q.1).trans_le (R5WLinkPrices.bound y)
    rwa [R5WKeys.lengthAt,address_eq R loadY] at l
  have bi : R5WBranches.base R z ≤ phys R w := by rw [← sw.2];exact base_le R _ _
  have law := Check.read R D (check j) seen ix (base_le R _ _) hi lt bi h
  have l : r < R5WKeys.lengthAt R (H₀) y := by rw [R5WKeys.lengthAt,address_eq R loadY,← atW];exact h
  have b₁ : i < R5WKeys.lengthAt R (H₀) x := by rwa [R5WKeys.lengthAt,address_eq R load]
  have a₁ : origin R (H₀) y ≤ origin R (H₀) x := by
    rw [origin,origin,address_eq R load,address_eq R loadY];exact lt.le
  have a₂ : R5WChanges.Copy R (H₀) x y (origin R (H₀) y) := by rwa [origin,address_eq R loadY]
  have cross' := cross (book mat ph (execute M (S)).choose_spec.1 live load).strict ok.sound laws top rules (support _ live)
    (support _ (R5WFreeze.earlier (S) (execute M (S)).choose_spec.1 my)) a₁ a₂ b₁ l
  simp only [origin,R5WPrices.col,address_eq R load,address_eq R loadY] at cross'
  have zero (v) (_ : (T e).member v) (q) (_ : q < R5WKeys.lengthAt R (H₀) v) := R5WKeys.zero_height ok top v q
  refine (R5WLinkPrices.spent c price (reads c price ok laws top support e) (by rw [bare];exact zero) mx my due next l).trans ?_
  rw [Law,atZ,atW,cross'] at law
  exact law.symm
end
end R5WLinkPrices
