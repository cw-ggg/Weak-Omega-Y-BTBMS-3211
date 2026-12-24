import R5WRenderImage
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChanges R5WInternal R5WPool R5WBranches R5WFreeze
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) {Γ : Set (Y → U)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r : Old V} {z w i j : Num V} {a b : O H}

open R5WHistory (Listed Attached Reaches Prior Simple Correct)
variable {m : Nat} {A : R5WCode.Decoder m} {d : Num V → Num V} {f : Old V} {p s : Num V}

def Inspected (d : Num V → Num V) := ∀ i s z, Listed R (d i) (base R z) s →
  Attached R s (base R z) (word R z) s → col R z < len R (word R z) → ∀ k j,
    let a := entire R s (phys R z) k
    Layout R z k j a ∧ ((R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero) → Covered R s (phys R z) a)

theorem inspected {h : Num V → Num V} {Q : R5WHistory.Extra m} (names : BareRun.Named H)
    (src : Source R A d) (book : R5WHistory.Book R H A Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ j, (check m).check R (d j)) : Inspected R d := by
  intro i s z t u l k j
  obtain ⟨n,w⟩ := R5WMixedRows.unbounded R names ad fall (R.pair (h i) (R.pair s (R.pair z (R.pair k j))))
  have q := ok n _ w
  simp only [R.left_pair,R.right_pair] at q
  apply q
  have e : R5WMixedRows.terminal R m (h i) = d i := (book.finish i).2
  have ne : d i ≠ R.zero := by
    have f := fall i (R.S i) ((R5WBlocks.lt_next R).mpr le_rfl)
    apply f (fun _ b => b ≠ R.zero) (fun _ b => (b.eq (R.M.K R.zero)).neg)
    rintro _ _ b h ⟨j,l,_⟩ eq
    exact (R5WBlocks.zero_le R j).not_gt ((l.trans_le ((src.marked i).2.1.1 b h).1).trans_eq eq)
  rw [Witness,e];exact ⟨ne,t,u,l⟩

variable {R} (matchF : Matches R names ad B keys F) (ph : R5WFreeze.Physical R B) (run : F.run g)
  (src : R5WBranches.Source R A d) (pool : ∀ j, R5WBlocks.member H R d (u j)) (seenAll : Inspected R d)
include matchF ph run src pool seenAll

theorem residual {k : Num V} (live : Live F g x) (load : Load R H x z f) (seen : Listed R (d j) (base R z) s)
    (attach : Attached R s (base R z) (word R z) s) (lower : R5WFreeze.start R z ≤ k) :
    Valid R H x (entire R s (phys R z) k) ∧ ∀ j, Layout R z k j (entire R s (phys R z) k) := by
  have l := (layer_of matchF ph run src pool live load).1
  have q := seenAll j s z seen attach l k
  have keep : R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero := by
    by_cases e : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos e] at lower
      exact .inl ((R5WBlocks.next R).mp lower)
    exact .inr e
  refine ⟨?_,fun j => (q j).1⟩
  intro i b h
  obtain ⟨p,_,e,r⟩ := (q R.zero).2 keep i b h
  rw [BoundAt,originAt,address_eq R load,e]
  rcases lt_or_ge p (phys R z) with u|u
  · obtain ⟨a,w⟩ := logged matchF ph run src pool live load seen attach u (r u)
    exact .inr ⟨a,p,rfl,w⟩
  exact .inl ((R5WBlocks.lt_next R).mpr u)

theorem initial (live : Live F g x) : ∃ z f v, Load R H x z f ∧ Valid R H x v ∧
    ∀ j, Layout R z (R5WFreeze.start R z) j v := by
  have mem := ((F.bottom_mem _ x).mp live).1
  rw [matchF.table] at mem
  obtain ⟨_,_,_,child⟩ := mem
  obtain ⟨_,_,_,_,load,_⟩ := Child.read R child
  obtain ⟨_,_,_,seen,attach⟩ := layer_of matchF ph run src pool live load
  exact ⟨_,_,_,load,residual matchF ph run src pool seenAll live load seen attach le_rfl⟩
end
end R5WRender
