import R5WGoodPartPool
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  {K L : Type} [LinearOrder K] [LinearOrder L] [LinearOrder C]
  {Z : Fibre H K (O H)} {T : Table (Old V) Unit L (O H)} {use : C → Prop} {enc : C → Old V}

/-- A decomposition of one stripped letter into complete siblings. All
comparisons and payments are local to the actual letters of this band. -/
structure Blocks (H : HeadData V) (Z : Fibre H K (O H)) (T : Table (Old V) Unit L (O H))
    (use : C → Prop) (enc : C → Old V) where
  row : C → Old V
  len : C → Num V
  kid : C → Num V → Old V
  tag : Old V → Label H
  low : Def V (up {old} (mark (H := H))) (fun z => tag z.1 = ↑z.2)
  read : Test H (up {old} old) (fun z => ∃ c, use c ∧ enc c = z.1 ∧ row c = z.2)
  dom : ∀ c, use c → Graph.OnDomain (part V) (row c) (OldInduction.old H (len c))
  atKid : ∀ c, use c → ∀ i, smallLt H i (len c) → At H (row c) i (kid c i)
  same : Old V → Old V → Prop
  test : ∀ s : Old V, ∃ g : Old V, ∀ x y, Mem (part V) x s → Mem (part V) y s →
    (Graph.Entry (part V) g x y ↔ same x y)
  eq : ∀ c d, use c → use d → ∀ i, smallLt H i (len c) → smallLt H i (len d) →
    (same (kid c i) (kid d i) ↔ R5WRead.letter Z T tag (fun _ => false) (kid c i) =
      R5WRead.letter Z T tag (fun _ => false) (kid d i))
  weak : letI := numOrder H
    let key := R5WRead.letter Z T tag (fun _ => false)
    ∀ c, use c → ∀ i j, i ≤ j → j < len c → key (kid c j) ≤ key (kid c i)
  split : letI := numOrder H
    let key := R5WRead.letter Z T tag (fun _ => false)
    ∀ c d, use c → use d → d < c → ∃ i, i < len c ∧
      (∀ j, j < i → j < len c ∧ j < len d ∧ key (kid c j) = key (kid d j)) ∧
      (i < len d → key (kid d i) < key (kid c i))

def Payments (B : Blocks H Z T use enc) (closed picked : Old V → Prop) :=
  ∀ c, use c → ∀ i, smallLt H i (B.len c) → let x := B.kid c i
    (B.tag x = ⊥ ∧ T.member x ∧ ∃ z, closed z ∧ T.key x < T.key z ∧ T.size x < T.size z) ∨
    (B.tag x ≠ ⊥ ∧ Z.member x ∧ Z.name x = B.tag x ∧
      ∃ z, picked z ∧ Z.name z = B.tag x ∧ Z.key x < Z.key z ∧ Z.size x < Z.size z)

namespace Blocks
variable (B : Blocks H Z T use enc)

abbrev key := R5WRead.letter Z T B.tag (fun _ => false)

theorem smaller {x y} (l : B.key x < B.key y) : B.tag x ≤ B.tag y := by
  rcases R5WRead.letter_lt l with e|⟨e,_⟩
  · exact e.le
  exact e.le

theorem row_inj {c d} (u : use c) (v : use d) (eq : B.row c = B.row d) : c = d := by
  letI := numOrder H
  have no (x y) (a : use x) (b : use y) (e : B.row x = B.row y) (l : y < x) : False := by
    obtain ⟨i,p,_,r⟩ := B.split x y a b l
    have atY : At H (B.row y) i (B.kid x i) := e ▸ B.atKid x a i p
    have t : i < B.len y := (B.dom y b).domain atY
    exact (r t).ne (congrArg B.key ((B.dom y b).single (B.atKid y b i t) atY))
  exact le_antisymm (le_of_not_gt (no c d u v eq)) (le_of_not_gt (no d c v u eq.symm))

variable {Z' : Fibre M.toHeadData K (O M.toHeadData)} {T' : Table (Old V) Unit L (O M.toHeadData)}
  (B' : Blocks M.toHeadData Z' T' use enc)

theorem readRows (names : BareRun.Named M.toHeadData) (inj : Injective enc) {v : Num V → C}
    (ad : Admissible M.toHeadData (enc ∘ v)) (valid : ∀ i, use (v i)) :
    Admissible M.toHeadData (B'.row ∘ v) := by
  let H := M.toHeadData
  let P := fun x y => ∃ c, use c ∧ enc c = x ∧ B'.row c = y
  obtain ⟨u,f⟩ := R5WLimits.value_set ad
  have t (i) : Mem (part V) (enc (v i)) u := (f _).mpr ⟨i,rfl⟩
  obtain ⟨b,h⟩ := collectOld M names (P := P) B'.read.read u
  have r (i) : Mem (part V) (B'.row (v i)) b := by
    obtain ⟨_,m,c,_,l,rfl⟩ := h _ (t i) ⟨_,_,valid i,rfl,rfl⟩
    rwa [← inj l]
  obtain ⟨s,q⟩ := Image.double H.model u b
  obtain ⟨w,e⟩ := PairLex.unionSet H.model s
  obtain ⟨g,d⟩ := (squares (M := M) (P := P) B'.read).restrict w
  obtain ⟨a,p⟩ := ad
  let Q := fun x y => ∃ z, Graph.Entry (part V) a x z ∧ Graph.Entry (part V) g z y
  have eq (i y) : Q (OldInduction.old H i) y ↔ (B'.row ∘ v) i = y := by
    constructor
    · rintro ⟨z,l,m⟩
      obtain rfl := (p.2 _ _).mp l
      obtain ⟨_,_,c,_,eq',rfl⟩ := (d _ _).mp m
      exact congrArg B'.row (inj eq').symm
    rintro rfl
    exact ⟨_,(p.2 i _).mpr rfl,(d _ _).mpr ⟨(e _).mpr ⟨_,(q _).mpr (.inl rfl),t i⟩,
      (e _).mpr ⟨_,(q _).mpr (.inr rfl),r i⟩,_,valid i,rfl,rfl⟩⟩
  have sm : R5WPrices.Binary (W := part V) Q := by
    open Bare.Endpoint.Local in
      refine binary (H := H) (Safe.exOld H ?_)
    intro X Γ π m z l
    have x : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
    exact (Safe.entry_old_def (x := Prod.fst ∘ π) (y := z) (z := fun _ => a)
      (.const _ (.old a.property)) (m.term (x.fst old)) l).and
      (Safe.entry_old_def (x := z) (y := Prod.snd ∘ π) (z := fun _ => g)
        (.const _ (.old g.property)) l (m.term (Bare.Endpoint.Local.Term.snd _ _ _)))
  obtain ⟨k,dom,z⟩ := R5WPrices.graph H.model (NatPlus.wObj H) sm (by
    intro x mx
    obtain ⟨i,rfl⟩ := NatPlus.numbers H x mx
    exact ⟨_,fun y => (eq i y).trans eq_comm⟩)
  exact ⟨k,dom,fun i y => (z _ _).trans ((and_iff_right (NatPlus.mem H i)).trans (eq i y))⟩

end Blocks
end
end R5WGoodPart
