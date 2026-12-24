import R5WLinkPricesActual
import R5WKeysSelected
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WRender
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
  {k : Keys V (WithBot K)} {p : Ranking M.toHeadData}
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

open R5WCode R5WHistory R5KProgram
abbrev checks (D : Decoder n) (W : Extra n := R5WSiblings.unitCheck n) :=
  R5WLinkPrices.checks D ((check n).and W)

variable {E : BitTest (good n)}

theorem joint (cert : Certified D E) (l : D.Linear) (W : Extra n := R5WSiblings.unitCheck n) :
    ∃ D' : Decoder n, Certified D' E ∧ D'.Linear ∧ Verified D' (checks D' W) ∧
      D'.output = D.output ∧ D'.audit = D.audit ∧ D'.compare = D.compare ∧
      ∀ k, D.SafeWords k → D'.SafeWords k := R5WLinkPrices.joint cert l ((check n).and W)

theorem full (R : RawModel (Tests V)) (names : BareRun.Named H) :
    ∃ (A B K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder K)
      (ord : R5WKeys.TextOrder R H A) (P : R5WKeys.Parts H A B) (s : Scale R ord K) (k : Keys V (WithBot K)),
      R5WKeys.Complete R ord P ∧ R5WKeys.Reads R P k ∧ (∀ x i, k.value x i = ↑(s.value (x,.cut i))) ∧
      Safe.LocalKey H k := by
  obtain ⟨A,B,_,o,f,_,ord,P,_,top,_⟩ := R5WKeys.full R names
  obtain ⟨K,t,⟨s⟩⟩ := scale R ord names
  obtain ⟨k,w⟩ := keys top s names
  exact ⟨A,B,K,o,f,t,ord,P,s,k,top,w⟩

variable (cert : Certified D E) (s : Scale R b K) (value : ∀ x i, k.value x i = ↑(s.value (x,.cut i)))
  (top : R5WKeys.Complete R b P) (bare : F.cap 0 = R5WKeys.bare R b)
  (history : Book R M.toHeadData D (checks D W) d t)
  (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
  (mark : ∀ j, Marked R D (d j)) (fall : ∀ i j, i < j → R5WInternal.Earlier R (d j) (d i))
  (pool : ∀ j, R5WBlocks.member M.toHeadData R d (u j))
include cert s value top bare history old mark fall pool

theorem panel : ∃ r : R5WKeys.Reads R P k, ∃ v : R5WKeys.Valid R (L₀) P (T),
    PhysicalRow (R5WKeys.panel _ (mat) r v) ∧ Nonempty (∀ e, R5WChanges.Prices (R5WKeys.panel _ (mat) r v) e) := by
  have run := (execute M (S)).choose_spec.1
  have src := R5WLinkPrices.source history mark
  obtain ⟨ok,laws,_,_,_,tail⟩ := R5WLinkPrices.checked_layers R names history.finalCheck old fall
  have seen := inspected R names src history old fall (fun j => (tail j).1)
  have read (x) (live : Live (S) (execute M (S)).choose x) :
      R5WPrices.Reads R D (R5WPrices.col R (H₀) x) (P.height x) (R5WKeys.lengthAt R (H₀) x) := by
    obtain ⟨_,_,_,load,w,q⟩ := initial mat ph run src pool seen live
    exact R5WLinkPrices.row (book mat ph run live load).strict ok.sound laws top
      (R5WLinkPrices.support_of_layout laws ok.sound load w q)
  have v := R5WKeys.valid_live mat ph run src pool cert (R5WKeys.selectedBound R names ad k p h J adm) read
  have r : R5WKeys.Reads R P k := by
    constructor
    intro x y i j
    rw [value,value,WithBot.coe_lt_coe,cut_lt top]
  refine ⟨r,v,R5WKeys.physicalRow mat r v,⟨fun e => c.prices price r v e ?_ ?_⟩⟩
  · exact fun x mx => read _ (earlier (S) run mx)
  intro x _ i _
  rw [bare]
  exact R5WKeys.zero_height ok top x i

open R5WChoose R5WModelReview R4Forest
theorem actual :
    let S₁ := (S)
    let v := view V (execute M S₁).choose
    let T₁ := S₁.actual v
    Linked R (L₀) k T₁ d ∧
    (∀ u e, Adjacent u e → ∀ b, Change (T₁ u) (T₁ e) b) ∧
      (letI := numOrder M.toHeadData
       letI := numBot (H := M.toHeadData) S₁.h
       ∀ a, S₁.kept v a (R5WChart.last _) → ∀ u e, Adjacent u e → ∀ x, S₁.picked v u x →
         (T₁ u).name x = ↑a → (∃ b, (T₁ e).leastBad S₁.D b ∧ b ≤ (T₁ e).name x) → (T₁ e).name x < ↑a →
         ∃ z, S₁.picked v e z ∧ (T₁ e).name z = (T₁ e).name x ∧
           (T₁ e).key x < (T₁ e).key z ∧ (T₁ e).size x < (T₁ e).size z) := by
  intro S₁ v₁ T₁
  have link := R5WLinkPrices.linked c price s value top bare history old mark fall pool
  obtain ⟨r,v,rows,⟨cost⟩⟩ := panel c price cert s value top bare history old mark fall pool
  have src := R5WLinkPrices.source history mark
  have test (i) := (history.finalCheck i).2.2.2.2.2.2.2
  exact ⟨link,R5WChanges.actual R names ad k p h J adm c.groups price src pool test
    (R5WKeys.panel _ (mat) r v) cost rows link⟩
end
end R5WRender
