import R5WCodePath
import R5WCodeSound
import R5KProgramWalk
import R5KProgramCompiler

/-! Compile both tests on all inputs. Build the declared order, its top and
its closed-segment embedding using only internal validity of the same programs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WCode
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WeakE Relation
open OneY.PairPTO.ACA OmegaY.PTO.Gap R4Reverse
open Primrec (fst snd const)
variable {n i j k : Nat} {C : Test} {x y : Expr}

theorem pr_read (n : Nat) (h : Primrec₂ C) : Primrec (read n C) := by
  have ps := Primrec.ofNat Data
  have w := R5KProgram.pr_walk.comp (const (Fn n))
    (Primrec.list_cons.comp (fst.comp ps) (fst.comp (snd.comp ps)))
  have a := Primrec.option_bind w (g := fun i x => if C x (Denumerable.ofNat Data i).2.2 then
    some x else none) (.mk (Primrec.ite (Primrec.eq.comp
      (h.comp snd ((snd.comp (snd.comp ps)).comp fst)) (const true))
      (Primrec.option_some.comp snd) (const none)))
  refine (Primrec.nat_casesOn (h := fun _ i => read n C (i+1)) Primrec.id
    (const (some (Fn n))) (.mk (a.comp snd))).of_eq ?_
  intro i; cases i <;> rfl

theorem pr_carrier (n : Nat) (h : Primrec₂ C) : PrimrecPred (carrier n C) :=
  Primrec.eq.comp (Primrec.option_isSome.comp (pr_read n h)) (const true)

theorem pr_earlier (n : Nat) (h : Primrec₂ C) : PrimrecRel (earlier n C) := by
  have w : Primrec (word n C) := Primrec.option_getD.comp (pr_read n h) (const Expr.nil)
  exact (R5KProgram.pr_lt.comp (w.comp fst) (w.comp snd)).or
    ((Primrec.eq.comp (w.comp fst) (w.comp snd)).and (Primrec.nat_lt.comp fst snd))

structure Programs (n : Nat) (C : Test) where
  check : Primrec₂ C
  domain : R5KProgram.BitTest (fun i _ => carrier n C i)
  relation : R5KProgram.BitTest (earlier n C)

theorem compile (n : Nat) (h : Primrec₂ C) : Nonempty (Programs n C) := by
  obtain ⟨d⟩ := R5KProgram.bitTest (R := fun i _ => carrier n C i) ((pr_carrier n h).comp fst)
  obtain ⟨r⟩ := R5KProgram.bitTest (pr_earlier n h)
  exact ⟨⟨h,d,r⟩⟩

theorem path_lt (h : TransGen Raw.Step x y) (g : Generated y) : ExprLt x y := by
  induction h with
  | single s =>
    obtain ⟨ne,m,e⟩ := s
    exact R4Validity.fs_lt g ne e
  | tail _ s ih =>
    have e := g
    obtain ⟨m,hm⟩ := g
    have l := ih ⟨m,hm.head s⟩
    obtain ⟨ne,j,hj⟩ := s
    exact _root_.trans l (R4Validity.fs_lt e ne hj)

theorem top_unique (h : read n C i = some (Fn n)) : i = 0 := by
  rcases source h with ⟨e,_⟩ | p
  · exact e
  · exact False.elim (irrefl _ (path_lt p (generatedFn n)))

theorem below_top (h : carrier n C i) (hi : 0 < i) : earlier n C i 0 := by
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp h
  left; rw [word_eq e]
  exact path_lt (positive_iff.mp ⟨_,hi,e⟩).1 (generatedFn n)

namespace Programs
variable (P : Programs n C)

def dom := some (indexOf P.domain.program)
def rel := indexOf P.relation.program

theorem spec : Spec n C (indexOf P.domain.program) P.rel :=
  ⟨fun i => P.domain.std i i, P.relation.std⟩

theorem inside (i : Nat) : Descent.inside standard P.dom i ↔ carrier n C i := P.spec.dom i

def order (v : AllModels k P.dom P.rel) : Declared.Order where
  dom := P.dom
  rel := P.rel
  domain_dec := ((pr_carrier n P.check).of_eq fun i => (P.inside i).symm).computablePred
  edge_dec := by
    have d := pr_carrier n P.check
    refine ((d.comp fst).and ((d.comp snd).and ((pr_earlier n P.check).comp fst snd))).computablePred.of_eq ?_
    intro z; simp only [Descent.restrict,P.inside,P.spec.rel]
  wo := v.wo

variable (v : AllModels k P.dom P.rel) (ok : Total n C)
include ok v in
theorem stops : Acc Raw.Step (Fn n) := by
  let Q := P.order v
  have aux (a : Domain Q) : ∀ x, read n C a.val = some x → Acc Raw.Step x := by
    induction a using Q.wo.wf.induction with
    | h a ih =>
      intro x hx
      constructor
      intro y s
      obtain ⟨j,d,e,l⟩ := P.spec.extend ok hx s
      exact ih ⟨j,d⟩ l _ e
  exact aux ⟨0,(P.inside 0).mpr rfl⟩ _ rfl

include v ok in
theorem covered (a : AtMost n) : ∃ i, read n C i = some a.val.val := by
  rcases a.property with l|e
  · have path := R4Validity.reachable (P.stops v ok) (generatedFn n) a.val.property.1 l
    obtain ⟨i,_,h⟩ := positive_iff.mpr ⟨path,ok _ path⟩
    exact ⟨i,h⟩
  · rw [e]; exact ⟨0,rfl⟩

/-- Unbounded least search terminates on this subtype. Neither order test uses this search. -/
def code (a : AtMost n) := Nat.find (P.covered v ok a)

theorem read_code (a : AtMost n) : read n C (P.code v ok a) = some a.val.val :=
  Nat.find_spec (P.covered v ok a)

theorem code_le (a : AtMost n) (e : read n C i = some a.val.val) : P.code v ok a ≤ i :=
  Nat.find_min' (P.covered v ok a) e

def put (a : AtMost n) : Domain (P.order v) :=
  ⟨P.code v ok a,(P.inside _).mpr (by rw [carrier,P.read_code]; rfl)⟩

theorem put_top : (P.put v ok ⟨layer n,.inr rfl⟩).val = 0 :=
  top_unique (P.read_code v ok ⟨layer n,.inr rfl⟩)

theorem compare (a b : AtMost n) : edge (P.order v) (P.put v ok a) (P.put v ok b) ↔
    prior a.val b.val := by
  change standard P.rel (P.code v ok a) (P.code v ok b) ↔ _
  rw [P.spec.rel,earlier,word_eq (P.read_code v ok a),word_eq (P.read_code v ok b)]
  refine ⟨?_,Or.inl⟩
  rintro (l|⟨e,h⟩)
  · exact l
  · have eq : a = b := Subtype.ext (Subtype.ext e)
    exact False.elim ((congrArg (P.code v ok) eq).not_lt h)

def certificate (v : AllModels (n+1) P.dom P.rel) (ok : Total n C) : Certificate n :=
  ⟨P.order v,v,P.put v ok,P.compare v ok⟩

end Programs
end R5WCode
