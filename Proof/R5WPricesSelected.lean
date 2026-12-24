import R5WPricesGroups
import R5WKeysPanel

/-! Before the middle cut, a residual positive head of an unselected
record is compared at its physical boundary without a positive price. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace R5WPrices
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

namespace Archive

theorem len_cases (x : Old V) : (Y).len x = R5WKeys.lengthAt R M.toHeadData x ∨
    (Y).len x = clear R names x := by
  unfold selected R5WChart.selected R5WChart.trim
  dsimp only; split
  · exact .inl rfl
  exact .inr rfl

theorem boundary {e : Event (c.groups.source price)} {x : Old V} (live : (T e).member x)
    (lt : (Y).len x < R5WKeys.lengthAt R M.toHeadData x) :
    e ≤ middle _ ∧ (Y).len x = clear R names x := by
  have q := (len_cases (R := R) (names := names) (ad := ad) (k := k) (p := p) (h := h) (J := J)
    (adm := adm) x).resolve_left lt.ne
  refine ⟨le_of_not_gt fun l => ?_,q⟩
  have m := ((S).inter (execute M (S)).choose_spec.1 e ⟨⟨_,l⟩⟩ x).mp live _ l
  have z := (select_iff R names ad k p h J adm c.groups price x ((Y).len x)).mpr
    ⟨m,by
      have t := (R5WKeys.num_order names _ _ R.less).mpr lt
      letI := numOrder M.toHeadData
      exact ⟨q.ge,t⟩⟩
  letI := numOrder M.toHeadData
  exact z.2.false

variable (r : R5WKeys.Reads R P k)
  (v : R5WKeys.Valid R (c.groups.scan (grid M) price) P ((setup R names ad k p h J adm c.groups price).actual (view V (execute M (setup R names ad k p h J adm c.groups price)).choose)))

/-- These tests concern single physical letters on the current members. -/
def prices (e : Event (c.groups.source price))
    (read : ∀ x, (T e).member x → Reads R D (col R M.toHeadData x) (P.height x) (R5WKeys.lengthAt R M.toHeadData x))
    (zero : ∀ x, (T e).member x → ∀ i < R5WKeys.lengthAt R M.toHeadData x,
      (val R (col R M.toHeadData x) i = R.zero → P.height x i = F.cap 0) ∧
      (val R (col R M.toHeadData x) i ≠ R.zero → F.cap 0 < P.height x i)) :
    R5WChanges.Prices (R5WKeys.panel _ (same R names ad k p h J adm c.groups price) r v) e := by
  refine c.paid.prices price _ e (D := D) (f := P.height) (fun x l => (read x l).short (v.len _ _ l))
    ?_ (fun _ _ _ _ s => R5WKeys.second R P.height s) ?_ (fun _ => rfl)
  · intro x l i g
    have w := (stop_at R names x).choose_spec.2 _ ((R5WKeys.num_order names _ _ R.less).mpr g)
    exact (zero x l i w.1).1 w.2
  intro x l q b
  change R5WKeys.cell R M.toHeadData P.height x ((Y).len x) = ↑q at b
  have t := (R5WKeys.live R P.height x ((Y).len x) (H := M.toHeadData)).mp (b.symm ▸ WithBot.coe_ne_bot)
  obtain ⟨m,e⟩ := c.boundary price l t
  refine ⟨m,?_⟩
  rw [R5WKeys.second R P.height b]
  apply (zero _ l _ t).2
  rw [e] at t ⊢
  exact fun u => (stop_at R names x).choose_spec.1 ⟨t,u⟩
end Archive
end
end R5WPrices
