import R5WLetterRowsCell
/-! 只从本次实出现中选择原像，使用预执行自身的可读优先序。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WJoin
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (i : Fin (n+1))
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))

abbrev mother (H : HeadData V) (R : RawModel (Tests V)) (r : Old V) := R5WFreeze.address R H r
abbrev finger (r : Old V) (k j : Num V) := R5WPrices.index R D H₀ r (R.S k) (place X.audit i r k j)
abbrev dataAt (r : Old V) (k j v : Num V) :=
  input R (mother H₀ R r) (finger X i r k j) v (num H₀ (n-i.val))

def Candidate (a s : Old V) := ∃ z : X.rows.Occ, ∃ j v,
    R5WPrices.Letter X.letters (X.audit.tails z i j) a ∧
    Frame R (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
    ticket H₀ z.val.1 (dataAt X i z.val.1 z.val.2 j v) = s

theorem picked (z : X.rows.Occ) : X.pre.picked (view V (execute M X.pre).choose) X.pre.first z.val.1 :=
  sender R X.names X.ad X.k X.p X.h X.F X.adm z

theorem slots (z : X.rows.Occ) : Slots R H₀ z.val.1 :=
  fun p w => R5WTerminal.exactSlot ma ph run₀ p w (picked X z)

theorem physical (z : X.rows.Occ) {j : Num V} {c : X.C} (a : X.audit.tails z i j = ↑c) :
    let t := finger X i z.val.1 z.val.2 j
    t < R5WKeys.lengthAt R H₀ z.val.1 ∧
    R5WPrices.keep R D (R5WPrices.col R H₀ z.val.1) (R.S z.val.2) t ∧
    X.P.height z.val.1 t ∈ Set.Ico (X.trim.alpha.cap (n-i.val)) (X.trim.alpha.cap (n-i.val+1)) ∧
    X.trim.alpha.strip (n-i.val) (X.P.height z.val.1 t) = c := by
  have hi := upper X.audit i z j
  have lo := (live_iff X.audit i z j).mp (by rw [a];exact WithBot.coe_ne_bot)
  change X.trim.alpha.extract (n-i.val) (rawAt X.audit i z.val.1 z.val.2 j) = ↑c at a
  rw [R5WPrices.Alphabet.extract,if_pos lo] at a
  simp only [R5WGoodPart.rawAt,R5WPrices.form] at lo hi a
  split at lo <;> rename_i l
  · rw [if_pos l] at hi a
    unfold R5WPrices.size at l
    have t := (R5WPrices.pos R D l).choose_spec
    have bound := (R5WKeys.num_order X.names _ _ R.less).mp z.property.2
    have e := R5WKeys.selectedBound R X.names X.ad X.k X.p X.h X.F X.adm z.val.1
    refine ⟨?_,?_,⟨WithBot.coe_le_coe.mp lo,WithBot.coe_lt_coe.mp hi⟩,WithBot.coe_eq_coe.mp a⟩
    · rw [finger,R5WPrices.index,dif_pos l]
      exact t.1.trans_le ((R5WBlocks.next R).mpr (bound.trans_le e))
    rw [finger,R5WPrices.index,dif_pos l];exact t.2.1
  exact (WithBot.not_coe_le_bot _ lo).elim

theorem source (z : X.rows.Occ) :
    let p := mother H₀ R z.val.1
    (∃ f, Load R H₀ z.val.1 p f) ∧ (∃ m, R.left p = X.d m) ∧ len R (R.left p) ≤ R.left p ∧
    ∀ t, t < R5WKeys.lengthAt R H₀ z.val.1 → ∃ v, Frame R p t v := by
  obtain ⟨p,f,l⟩ := R5WTerminal.loaded ma ph (R5WChanges.present run₀ (picked X z))
  obtain ⟨a,b,e,w⟩ := R5WTerminal.anchor ma ph run₀ X.src X.pool (picked X z) l
  obtain ⟨⟨m,eq,o⟩,root⟩ := R5WTerminal.rooted X.src X.pool e
  have h := (root.move _ w.2.1).1.trans eq
  rw [w.2.2.1] at h
  have sz := ((X.src.marked m).2.1.1 _ le_rfl).1
  simp only [mother,R5WKeys.lengthAt,R5WFreeze.address_eq R l]
  refine ⟨⟨_,l⟩,⟨_,h⟩,by rw [h];exact sz,?_⟩
  intro t s
  rw [← w.2.2.1] at s ⊢
  exact frame R o eq sz w.2.1 s

theorem exists_candidate {c : X.C} (h : Used X.audit i c) : ∃ s, Candidate X i (X.letters.code c) s := by
  obtain ⟨z,j,f⟩ := h
  obtain ⟨v,a⟩ := (source X z).2.2.2 _ (physical X i z f).1
  exact ⟨_,z,j,v,⟨c,f,rfl⟩,a,rfl⟩

def Located (B : Data X i) := ∀ c, Used X.audit i c → ∃ z : X.rows.Occ, ∃ j v,
    X.audit.tails z i j = ↑c ∧ Frame R (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
    let q := dataAt X i z.val.1 z.val.2 j v
    B.len c = count R q ∧ ∀ k, k < count R q →
      Store R H₀ z.val.1 (R5WBranches.numeral H₀ (child R q k)) (B.kid c k)

end
end R5WLetterRows
