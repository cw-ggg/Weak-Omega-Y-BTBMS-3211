import R5WPricesPanel
import R5WKeysBody

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} (D : R5WCode.Decoder n) (names : BareRun.Named H)
  [LinearOrder A] [LinearOrder C] [LinearOrder B] (P : R5WKeys.Parts H A B)
  (F : Alphabet A C) {x : X → Old V} {i j : X → Num V}

/-- A test against the fixed pure caps at *one* physical height. -/
def Caps := ∀ d : Nat, ∀ {Y : Type} {Δ : Set (Y → U)} {r : Y → Old V} {a : Y → Num V},
  Term H Δ (old ∘ r) → Calc H Δ a → Def H Δ (fun z => F.cap d ≤ P.height (r z) (a z))

theorem caps_of_text (t : R5WKeys.TextOrder R H A) (ok : R5WKeys.Complete R t P)
    (pure : ∀ d, ∃ x c, t.weight x c = F.cap d) (names : BareRun.Named H) : Caps P F := by
  intro d Y Δ r a w u
  obtain ⟨y,c,e⟩ := pure d
  rw [ok.top,← e]
  exact (R5WKeys.weight_test R names t (x := r) (y := fun _ => y) w (Term.const H (.old y.property))
    (R5WKeys.rise_test R names w u) (Eval.constant H c)).neg.congr fun _ => not_lt

variable {P F} (cap : Caps P F)
include names cap

theorem level (d : Nat) (a : Term H Γ (old ∘ x)) (b : Calc H Γ i) (t : Calc H Γ j) :
    Def H Γ (fun z => F.lo d ≤ normal R D H P.height (x z) (i z) (j z)) := by
  refine ((R5WKeys.lt_test R names t (size_def R D names a b)).and
    (cap d a (index_def R D names a b t))).congr ?_
  intro z
  rw [form,Alphabet.lo]
  split <;> rename_i l <;> simp [l]

theorem start_exists (d : Nat) (r : Old V) (k : Num V) :
    let w := normal R D H P.height r k
    ∃ s, ¬ F.lo (d+1) ≤ w s ∧ ∀ t < s, F.lo (d+1) ≤ w t := by
  intro w
  have v := level R D names cap (d+1) (Γ := {nat}) (x := fun _ => r) (j := id)
    (Term.const H (.old r.property)) (Eval.constant H k) (Eval.number H (.inl rfl))
  obtain ⟨s,l,m⟩ := leastNum H v.neg.forget ⟨size R D H r k,by simp [form,Alphabet.lo]⟩
  exact ⟨s,l,fun t h => not_not.mp (m _ ((R5WKeys.num_order names _ _ R.less).mpr h))⟩

def offset (names : BareRun.Named H) (cap : Caps P F) (d : Nat) (r : Old V) (k : Num V) :=
  (start_exists R D names cap d r k).choose

theorem offset_def (d : Nat) (a : Term H Γ (old ∘ x)) (b : Calc H Γ i) :
    Calc H Γ (fun z => offset R D names cap d (x z) (i z)) := by
  have t : Calc H (up Γ nat) (Prod.snd : X × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have k : Calc H (up (up Γ nat) nat) (Prod.snd : (X × Num V) × Num V → Num V) := Eval.number H (Term.snd H _ _)
  have l := level R D names cap (d+1) (x := x ∘ Prod.fst) (a.fst nat) (b.fst nat) t
  have w := level R D names cap (d+1) (x := x ∘ Prod.fst ∘ Prod.fst) ((a.fst nat).fst nat)
    ((b.fst nat).fst nat) k
  refine (l.neg.and (((R5WKeys.lt_test R names k (t.fst nat)).imp w).all (numbers H))).congr ?_
  rintro ⟨r,s⟩
  have e := (start_exists R D names cap d (x r) (i r)).choose_spec
  change _ ↔ (start_exists R D names cap d (x r) (i r)).choose = s
  exact ⟨fun q => le_antisymm (le_of_not_gt fun h => q.1 (e.2 _ h))
    (le_of_not_gt fun h => e.1 (q.2 _ h)),by rintro rfl;exact e⟩

omit names cap
variable {R D} {Y : Rows H}

/-- Local facts on physical letters alone. No price, row comparison or
prefix test is a field. -/
structure Audit (R : RawModel (Tests V)) (D : R5WCode.Decoder n) (P : R5WKeys.Parts H A B)
    (F : Alphabet A C) (Y : Rows H) where
  names : BareRun.Named H
  test : Caps P F
  read : ∀ x : Y.Occ, Reads R D (col R H x.val.1) (P.height x.val.1) (R.S x.val.2)
  bound : ∀ x : Y.Occ, ∀ i < R.S x.val.2, P.height x.val.1 i ∈ Set.Ico (F.cap 0) (F.cap (n+1))
  pos : ∀ x : Y.Occ, F.cap 0 < P.height x.val.1 (Y.clear x.val.1)

namespace Audit
variable (a : Audit R D P F Y)

abbrev full (_a : Audit R D P F Y) (x : Y.Occ) := normal R D H P.height x.val.1 (R.S x.val.2)

def split (x : Y.Occ) : F.Split n (a.full x) where
  start j := offset R D a.names a.test (n-j.val) x.val.1 (R.S x.val.2)
  spec j t := by
    have w := (start_exists R D a.names a.test (n-j.val) x.val.1 (R.S x.val.2)).choose_spec
    exact ⟨w.2 t,fun h => lt_of_not_ge (fun l => w.1 (h.trans ((a.read x).anti l)))⟩
  anti := (a.read x).anti
  bound t h := by
    unfold full normal word at *
    split at h <;> rename_i l
    · rw [dif_pos l]
      have y := a.bound x _ (R5WPrices.pos R D l).choose_spec.1
      exact ⟨WithBot.coe_le_coe.mpr y.1,WithBot.coe_lt_coe.mpr y.2⟩
    exact (h rfl).elim

def tails (x : Y.Occ) := (a.split x).tails R

theorem positive (x : Y.Occ) : ↑(F.cap 0) < a.full x R.zero := by
  let b := Y.clear x.val.1
  have l : b < R.S x.val.2 := (R5WBlocks.lt_next R).mpr
    (le_of_not_gt fun h => (show ¬(letI := numOrder H; x.val.2 < b) from by
      letI := numOrder H; exact x.property.1.not_gt) ((R5WKeys.num_order a.names _ _ R.less).mpr h))
  have w : ∃ t < R.S x.val.2, keep R D (col R H x.val.1) (R.S x.val.2) t ∧ F.cap 0 < P.height x.val.1 t := by
    by_cases h : keep R D (col R H x.val.1) (R.S x.val.2) b
    · exact ⟨b,l,h,a.pos x⟩
    have u := mt ((a.read x).iff_keep l).mpr h
    push Not at u
    obtain ⟨j,g,_,y⟩ := u
    obtain ⟨t,_,p,s,v⟩ := (a.read x).dom l g y
    exact ⟨t,p,s,(a.pos x).trans v⟩
  obtain ⟨t,k,h,p⟩ := w
  refine lt_of_lt_of_le ?_ ((a.read x).anti (R5WBlocks.zero_le R (count R D (col R H x.val.1) (R.S x.val.2) t)))
  rw [at_keep R D _ k h]; exact WithBot.coe_lt_coe.mpr p

theorem equal {x y : Y.Occ} (h : a.full x = a.full y) : a.tails x = a.tails y := by
  funext i
  have e : (a.split x).start i = (a.split y).start i := by
    have u (k) := (a.split x).spec i k
    conv at u => intro k; rhs; rw [congrFun h k]
    exact le_antisymm (le_of_not_gt fun l => (((a.split y).spec i _).mpr ((u _).mp l)).false)
      (le_of_not_gt fun l => ((u _).mpr (((a.split y).spec i _).mp l)).false)
  unfold tails Alphabet.Split.tails
  rw [e,h]
end Audit
end
end R5WPrices
