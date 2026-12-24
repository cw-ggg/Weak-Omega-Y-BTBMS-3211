import R5WLinkPricesJoint
import R5WRenderLink
set_option autoImplicit false
set_option maxHeartbeats 3200000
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

local notation "S" => setup R names ad k p h J adm c.groups price
local notation "T" => Setup.actual (S) (view V (Exists.choose (execute M (S))))
local notation "L₀" => c.groups.scan (grid M) price
local notation "H₀" => M.toHeadData
open R5WInternal R5WBranches R5WPool
local notation "mat" => R5WFreeze.same R names ad k p h J adm c.groups price
local notation "ph" => R5WFreeze.first R names ad k p h J adm c.groups price

variable {d : Num V → Num V} {b : R5WKeys.TextOrder R M.toHeadData A}
  {t : Num V → Num V} {W : R5WHistory.Extra n}

theorem source
    (history : R5WHistory.Book R (H₀) D (checks D ((R5WRender.check n).and W)) d t)
    (mark : ∀ j, Marked R D (d j)) : R5WBranches.Source R D d :=
  ⟨mark,fun j => (history.finalCheck j).1.2,fun j => (history.finalCheck j).2.2.2.2.1.2,
    fun j => (history.finalCheck j).2.2.2.1⟩

theorem actual (top : R5WKeys.Complete R b P) (bare : F.cap 0 = R5WKeys.bare R b)
    (history : R5WHistory.Book R (H₀) D (checks D ((R5WRender.check n).and W)) d t)
    (old : Admissible (H₀) (OldInduction.old (H₀) ∘ d))
    (mark : ∀ j, Marked R D (d j)) (fall : ∀ i j, i < j → R5WInternal.Earlier R (d j) (d i))
    (pool : ∀ j, R5WBlocks.member (H₀) R d (u j)) : R5WRender.Cursors R (L₀) (T) d := by
  have src := source history mark
  obtain ⟨ok,laws,check,rules,boundary,tail⟩ := checked_layers R names history.finalCheck old fall
  have seen := R5WRender.inspected R names src history old fall (fun j => (tail j).1)
  refine cursors c price ok laws top bare ?_ check rules boundary
  intro x live
  obtain ⟨_,_,_,load,v,layout⟩ := R5WRender.initial mat ph (execute M (S)).choose_spec.1 src pool seen live
  exact support_of_layout laws ok.sound load v layout

variable {k' : Keys V (WithBot K)} {a' : Audit R D P F (selected R names ad k' p h J adm)}
  (c' : Archive a' L) (cost : ∀ i, R5WLogic.Prices (L i)) (scale : R5WRender.Scale R b K)

theorem linked (value : ∀ x i, k'.value x i = ↑(scale.value (x,.cut i)))
    (top : R5WKeys.Complete R b P) (bare : F.cap 0 = R5WKeys.bare R b)
    (history : R5WHistory.Book R (H₀) D (checks D ((R5WRender.check n).and W)) d t)
    (old : Admissible (H₀) (OldInduction.old (H₀) ∘ d))
    (mark : ∀ j, Marked R D (d j)) (fall : ∀ i j, i < j → R5WInternal.Earlier R (d j) (d i))
    (pool : ∀ j, R5WBlocks.member (H₀) R d (u j)) :
    let s := setup R names ad k' p h J adm c'.groups cost
    R5WChanges.Linked R (c'.groups.scan (grid M) cost) k' (s.actual (view V (execute M s).choose)) d := by
  intro s
  have src := source history mark
  obtain ⟨ok,laws,_,rules,_,tail⟩ := checked_layers R names history.finalCheck old fall
  have seen := R5WRender.inspected R names src history old fall (fun j => (tail j).1)
  exact R5WRender.linked (R5WFreeze.first R names ad k' p h J adm c'.groups cost) src pool seen scale k'
    value (R5WFreeze.same R names ad k' p h J adm c'.groups cost) (execute M s).choose_spec.1 laws ok.sound
    rules (actual c' cost top bare history old mark fall pool)
end
end R5WLinkPrices
