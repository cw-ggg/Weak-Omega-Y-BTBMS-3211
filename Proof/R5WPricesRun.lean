import R5WPrices
set_option autoImplicit false
set_option maxHeartbeats 800000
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
  {d : R5WKeys.TextOrder R M.toHeadData A} (s : Sound R D) (b : R5WKeys.Checked R D)
  (ok : R5WKeys.Complete R d P) (t : Trim d (pureZero s names) C)

local notation "Y" => selected R names ad k p h J adm

include b ok in
theorem selectedAudit (g : ∀ x : (Y).Occ, Physical R D M.toHeadData x.val.1) : Audit R D P t.alpha (Y) := by
  refine audited s names t b ok g ?_ rfl
  intro x
  have u := (R5WChart.trim_iff _ _ _ _ _).mp x.property
  exact (R5WKeys.num_order names _ _ R.less).mp u.2.2

/- These are the two non-panel arguments of `Archive.prices`, with no
upper cap obligation on members dropped by the middle cut. -/
include b ok in
theorem priceInputs (member : Old V → Prop)
    (q : ∀ x, member x → Ordered R M.toHeadData x)
    (g : ∀ x, member x → ∀ i < R5WKeys.lengthAt R M.toHeadData x,
      Logged R M.toHeadData x (val R (col R M.toHeadData x) i)) :
    (∀ x, member x → Reads R D (col R M.toHeadData x) (P.height x) (R5WKeys.lengthAt R M.toHeadData x)) ∧
    (∀ x, member x → ∀ i < R5WKeys.lengthAt R M.toHeadData x,
      (val R (col R M.toHeadData x) i = R.zero → P.height x i = t.alpha.cap 0) ∧
      (val R (col R M.toHeadData x) i ≠ R.zero → t.alpha.cap 0 < P.height x i)) :=
  ⟨fun x l => read s ok (q x l) (g x l),fun x _ i _ => zero_at s ok names b t x i⟩

section
open R5WModelReview R5WChart
variable {Y₀ : Rows H} {L₀ : ∀ i, R5WClock.LocalOrder H (G i)} {W : Groups Y₀ L₀}
  {z : A} {U₀ : Five H (n+2)} (w : Paid R W z) (prices : ∀ i, R5WLogic.Prices (L₀ i))
  {i j : Event (W.source prices)} (names₀ : BareRun.Named H)

include names₀ in
theorem Paid.adjacent (g : Adjacent i j) (r : Old V) :
    let B := W.scan U₀ prices
    B.cut i r = B.cut j r ∨
    (B.cut j r = R.S (B.cut i r) ∧ B.due r (B.cut i r) = j ∧
      w.threshold prices i = w.threshold prices j ∧
      ((∃ k h, i = empty _ k h false ∧ j = empty _ k h true ∧ w.threshold prices j = bare z k) ∨
       (∃ x, i = paid _ x false ∧ j = paid _ x true ∧ w.threshold prices j = w.full x))) := by
  intro B
  apply or_iff_not_imp_left.mpr
  intro ne
  obtain ⟨_,d,a,t⟩ := B.changed g r ne
  have e (k) : k < B.cut j r ↔ k < R.S (B.cut i r) := by
    rw [R5WBlocks.lt_next,← (R5WPool.cast_order R names₀).le_iff_le,← (R5WPool.cast_order R names₀).lt_iff_lt]
    exact t k
  refine ⟨le_antisymm (le_of_not_gt fun l => ((e _).mp l).false)
    (le_of_not_gt fun l => ((e _).mpr l).false),d,?_⟩
  rcases a.step g with ⟨k,u,rfl,rfl⟩|⟨x,rfl,rfl⟩
  · exact ⟨(w.empty_at prices k u _).trans (w.empty_at prices k u _).symm,
      .inl ⟨k,u,rfl,rfl,w.empty_at prices k u _⟩⟩
  exact ⟨(w.right prices x _).trans (w.right prices x _).symm,.inr ⟨x,rfl,rfl,w.right prices x _⟩⟩
end

section
variable {r : Old V} {w : Num V}

/-- Tag 2 tests an actual parent reference. Non-entries have no parent. -/
theorem token_ok (e : R.left w ≠ R.S R.one → R.right w = R.zero)
    (l : R.left w = R.S R.one → R.right w ≤ baseAt R H r → ∃ a, R5WKeys.remembered R H r (R.right w) a) :
    TokenOK R H r w := by
  unfold TokenOK
  split
  · rename_i h
    apply or_iff_not_imp_left.mpr
    intro k
    obtain ⟨a,i,t,f⟩ := l h (le_of_not_gt k)
    exact ⟨a,i,t.symm,f⟩
  exact e ‹_›

/-- `Slot` gives the single-letter comparison with the pure upper cap. -/
theorem Physical.of_row {T : R5KProgram.BitTest (R5WInternal.good n)}
    (o : Ordered R H r) (g : ∀ i < R5WKeys.lengthAt R H r, Logged R H r (val R (col R H r) i))
    (u : R5WInternal.Row R D T w (baseAt R H r) (col R H r)) : Physical R D H r :=
  ⟨o,g,fun i l => (u i l).1.2.2.2.2.1⟩
end
end
end R5WPrices
