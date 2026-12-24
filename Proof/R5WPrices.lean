import R5WPricesCaps
import R5WPricesSelected

set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {m : ℕ} {D : R5WCode.Decoder m}
  [LinearOrder A] [LinearOrder C] [LinearOrder B] {d : TextOrder R H A} {p : Parts H A B}
  (s : Sound R D) (c : Complete R d p) {r : Old V} {u v i j : Num V}
open R5WLogic R5WCode R5WHistory R5KProgram R5WChart
variable {T : BitTest (good m)} (names : BareRun.Named H)

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WKeys.checks D ((extra D).and Q)

theorem joint (cert : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WKeys.joint cert l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,α,β,γ,δ,ε,ζ,η⟩ := h j g
  exact ⟨r,s,q,p,d,f,n,α,β,γ,δ,ε,(congruent B D b _).mpr ζ,η⟩

abbrev pureZero (s : Sound R D) (names : BareRun.Named H) := pureCaps s names (OldInduction.old H R.zero)

variable (b : R5WKeys.Checked R D) (t : Trim d (pureZero s names) C) {Y : Rows H}

structure Physical (R : RawModel (Tests V)) (D : Decoder m) (H : HeadData V) (r : Old V) : Prop where
  ordered : Ordered R H r
  logged : ∀ i < lengthAt R H r, Logged R H r (val R (col R H r) i)
  limit : ∀ i < lengthAt R H r,
    Tests V (indexOf D.compare.program) (val R (col R H r) i) (cap R (baseAt R H r) (m+1))

include b c t in
theorem zero_at (r : Old V) (i : Num V) :
    (val R (col R H r) i = R.zero → p.height r i = t.alpha.cap 0) ∧
    (val R (col R H r) i ≠ R.zero → t.alpha.cap 0 < p.height r i) := by
  rw [t.cap_eq];exact zero_height b c r i

include b c t in
theorem bounded (h : Physical R D H r) (l : i < lengthAt R H r) :
    p.height r i ∈ Set.Ico (t.alpha.cap 0) (t.alpha.cap (m+1)) := by
  constructor
  · have w := zero_at s c names b t r i
    exact (eq_or_ne (val R (col R H r) i) R.zero).elim (fun e => (w.1 e).ge) (fun e => (w.2 e).le)
  rw [t.cap_eq,c.top,← cap_equal s names d r]
  exact weight_lt s h.ordered d (h.logged _ l) (cap_logged s r _) (h.limit _ l)

/-- The caller supplies only unary conditions on the actual paid rows.
No hypothesis on a pair of reduced words or a cut is needed. -/
theorem audited (b : R5WKeys.Checked R D) (c : Complete R d p)
    (h : ∀ x : Y.Occ, Physical R D H x.val.1)
    (l : ∀ x : Y.Occ, x.val.2 < lengthAt R H x.val.1)
    (cl : Y.clear = clear R names) : R5WPrices.Audit R D p t.alpha Y where
  names := names
  test := caps_of_text R p t.alpha d c (fun j => by rw [t.cap_eq];exact ⟨_,_,rfl⟩) names
  read x := (read s c (h x).ordered (h x).logged).short ((R5WBlocks.next R).mpr (l x))
  bound x _ w := bounded s c names b t (h x) (w.trans_le ((R5WBlocks.next R).mpr (l x)))
  pos x := by
    have g : Y.clear x.val.1 ≤ x.val.2 := le_of_not_gt fun u =>
      (show ¬(letI := numOrder H; x.val.2 < Y.clear x.val.1) from by letI := numOrder H;exact x.property.1.not_gt)
        ((num_order names _ _ R.less).mpr u)
    apply (zero_at s c names b t _ _).2
    rw [cl] at g ⊢
    exact fun u => (stop_at R names _).choose_spec.1 ⟨g.trans_lt (l x),u⟩

/-- When the complete text order has been restricted to its image, the
tail alphabet and the old representatives require no further choice of data. -/
theorem alphabet {n : Nat} (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData)
    (d : TextOrder R M.toHeadData A) (s : Sound R D) (p : Parts M.toHeadData A B)
    (c : Complete R d p) (all : ∀ x, ∃ r i, d.weight r i = x) :
    ∃ (C : Type) (_ : LinearOrder C) (t : Trim d (pureZero s names) C), Nonempty (Letters p t.alpha) := by
  obtain ⟨C,o,⟨u⟩⟩ := trim d (pureZero s names) names all
  obtain ⟨w,e⟩ := Safe.catalogue M
  exact ⟨C,o,u,letters R names u w e c⟩
end
end R5WPrices
