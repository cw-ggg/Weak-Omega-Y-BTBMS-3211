import R5WCodeLocal
import R5KProgramGuardBase
import R5Local

/-! The finite guard removes internal strict linearity from the remaining obligation. -/
set_option autoImplicit false
namespace R5WCode
open TBMS.Native TBMSY.BTBMS.NER WeakE OmegaY.PTO OmegaY.PTO.Gap Thin Reduct
open R5KProgram.Finite R4Reverse OneY.PairPTO.ACA

variable {n k : Nat} {C : Test}

theorem generated_word {i : Nat} (h : carrier n C i) : TBMSY.BTBMS.NER.Raw.Generated (word n C i) := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  rw [word_eq hx]; exact generated hx

theorem standard_linear (n : Nat) (C : Test) :
    IsStrictTotalOrder {i // carrier n C i} (fun x y => earlier n C x.val y.val) where
  irrefl := by
    rintro x (h | ⟨_,l⟩)
    · exact irrefl _ h
    · exact lt_irrefl _ l
  trans := by
    rintro x y z (h|⟨e,l⟩) (g|⟨f,u⟩)
    · exact .inl (_root_.trans h g)
    · exact .inl (f ▸ h)
    · exact .inl (e.symm ▸ g)
    · exact .inr ⟨e.trans f,lt_trans l u⟩
  trichotomous := by
    intro x y h g
    obtain ⟨a,_,e⟩ := (R4Validity.generated_iff _).mp (generated_word x.property)
    obtain ⟨b,_,f⟩ := (R4Validity.generated_iff _).mp (generated_word y.property)
    have eq : word n C x.val = word n C y.val := by
      rw [← e,← f]
      apply congrArg R4Validity.enc
      exact le_antisymm (not_lt.mp fun l => g (.inl (by rw [← e,← f]; exact (R4Validity.lt_iff _ _).mpr l)))
        (not_lt.mp fun l => h (.inl (by rw [← e,← f]; exact (R4Validity.lt_iff _ _).mpr l)))
    exact Subtype.ext (le_antisymm (not_lt.mp fun l => g (.inr ⟨eq.symm,l⟩))
      (not_lt.mp fun l => h (.inr ⟨eq,l⟩)))

namespace Programs
variable (P : Programs n C)

def tests : Source (carrier n C) (earlier n C) := ⟨P.domain,P.relation⟩

def guard (g : Checked P.tests) : Programs n C := {P with domain := g.test}

theorem protect : Nonempty (Checked P.tests) := R5KProgram.Finite.protect _ (standard_linear n C)

/-- This applies even to a head whose numbers are externally nonstandard. -/
theorem linear (g : Checked P.tests) {U : Type} {V : Nat → U → U → Prop} (H : HeadData V) :
    IsStrictTotalOrder _ (edgeAt (Eliminate.relation H) (P.guard g).dom P.rel) := g.head H

/-- The same program indices occur in every model. -/
def Safe (k : Nat) : Prop := ∀ {U : Type} (V : Nat → U → U → Prop) (M : Thin.Model true k V),
    let W := Eliminate.relation M.toHeadData
    ¬ ∃ A, Reals V A ∧ Descent.Path W (Descent.restrict W P.dom P.rel) A

theorem safe_guard (g : Checked P.tests) (h : P.Safe k) : (P.guard g).Safe k := by
  intro U V M W
  rintro ⟨A,real,path⟩
  refine h V M ⟨A,real,fun i => ?_⟩
  obtain ⟨x,a,u,j,y,t,b,d,e,l⟩ := path i
  exact ⟨x,a,u,j,y,t,b,((g.head_inside M.toHeadData y).mp d).1,
    ((g.head_inside M.toHeadData x).mp e).1,l⟩

theorem valid (g : Checked P.tests) (h : (P.guard g).Safe k) :
    AllModels k (P.guard g).dom (P.guard g).rel :=
  fun V M => ⟨P.linear g M.toHeadData, (onDomain_iff M).mpr (h V M)⟩

end Programs

abbrev Guarded (n : Nat) := Σ P : Programs n (check n), Checked P.tests

theorem guarded (n : Nat) : Nonempty (Guarded n) := by
  obtain ⟨P⟩ := compiled n
  obtain ⟨g⟩ := P.protect
  exact ⟨⟨P,g⟩⟩

def Guarded.pair (s : Guarded n) : Programs n (check n) := s.1.guard s.2

def Guarded.certificate (s : Guarded n) (h : s.pair.Safe (n+1)) : Certificate n :=
  s.pair.certificate (s.1.valid s.2 h) (total_check n)

theorem iso (h : ∀ n, ∃ s : Guarded n, s.pair.Safe (n+1)) : Nonempty (R5Local.belowF ≃r Before) :=
  R5Local.iso_of_certificates fun n => (h n).elim fun s p => ⟨s.certificate p⟩

end R5WCode
