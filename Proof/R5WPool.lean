import R5WPoolRank
import R5WSiblingsBook

/-! Closed-pool input on a single decoder, history and old source graph. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Second R5WDescent R5WSeed Function
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m k : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WSiblings.checks D ((extra D).and Q)

theorem tight (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WSiblings.joint_tight c l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,⟨q,p⟩,d⟩ := h j g
  have eq : EntryLT B E = EntryLT B D := by funext x y; rw [EntryLT,EntryLT,b]
  refine ⟨r,s,⟨?_,?_⟩,d⟩
  · simpa only [Coherent,All,Triple,CleanLT,EarlierCol,eq] using q
  simpa only [Exterior,CleanLT,OuterLT,ltCol,EarlierCol,eq] using p

theorem available (m : Nat) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ Verified D (checks D Q) := by
  obtain ⟨D,T,c,l⟩ := R5WInternal.available m
  obtain ⟨E,a,b,h,_⟩ := tight c l Q
  exact ⟨E,T,a,b,h⟩

theorem layer_iff (m k : Nat) (Q : Extra m := R5WSiblings.unitCheck m) :
    (∃ D : Decoder m, D.SafeWords k) ↔ ∃ (D : Decoder m) (T : BitTest (good m)),
      Certified D T ∧ D.Linear ∧ Verified D (checks D Q) ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,a,b,h,_,_,_,s⟩ := tight c l Q
    exact ⟨E,T,a,b,h,(safe_iff a b).mp (s k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩

variable {U : Type} {V : Nat → U → U → Prop} {ex : Bool} {M : Thin.Model ex k V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V}

def Built (H : HeadData V) (D : Decoder m) (d : Num V → Num V) :=
  ∃ (K : Type) (_ : LinearOrder K) (key : Old V → K) (p : Ranking H),
    Compares H R D d key ∧ Priced H R p ∧
    ∃ I : Input H D d (pool R d H key p) p,
      I.forest.len = total R ∘ d ∧ I.forest.kid = kid H R d

theorem build (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (w : ∀ i, Decreasing R D (d i))
    (a : ∀ i, (extra D).check R (d i)) : Built R M.toHeadData D d := by
  let H := M.toHeadData
  obtain ⟨K,o,key,q⟩ := key_exists H R D d (fun i => (ok i).2.1) (fun i => (a i).1)
  obtain ⟨p,e⟩ := prices R M names
  have cmp := outer_realized H R D d q (fun i => (a i).2)
  obtain ⟨F,l,r⟩ := forest R d (pool R d H key p) names c ok w cmp
  obtain ⟨lt⟩ := test_closed R d names (numeric_less H R D d q)
  obtain ⟨le⟩ := test_closed R d names (numeric_priority R d names e)
  obtain ⟨all⟩ := addresses H R d names
  refine ⟨K,o,key,p,q,e,⟨all,lt,le,p.sizeFirst,F,?_⟩,l,r⟩
  intro i j t
  rw [r]
  rw [l] at t
  exact cover H R d i j ((congrFun (congrFun R.less j) _).mp ((num_lt names _ _).mpr t))

theorem of_book (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (b : Book R M.toHeadData D (checks D Q) d h) :
    Built R M.toHeadData D d :=
  build R names c ok (fun i => (b.finalCheck i).1.1.2) (fun i => (b.finalCheck i).2.2.1)

theorem verified_input (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (checks D Q))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) :
    ∃ h, Book R M.toHeadData D (checks D Q) d h ∧ Built R M.toHeadData D d := by
  obtain ⟨h,b⟩ := histories R names c v old ok
  exact ⟨h,b,of_book R names c ok b⟩
end
end R5WPool
