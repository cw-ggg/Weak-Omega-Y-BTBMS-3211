import R5WRebaseLive
import R5WRebaseLetter
import R5WRebaseOpen

/-! Combine the physical, branch, mixed order, and pair guards in one history test. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRebase
open R5WInternal R5WCode R5WBlocks R5WBranches R5WPool OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WHistory Function R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m k : Nat} {D : Decoder m} {T : BitTest (good m)}

theorem audit_congr {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (audit E).check R x ↔ (audit D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b; rw [EntryLT,EntryLT,e]
  simp only [audit,Check,Weak,Split,Less,BlockLT,BodyLT,EarlierCol,f]

theorem decode_congr {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (decodeAudit E).check R x ↔ (decodeAudit D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b; rw [EntryLT,EntryLT,e]
  simp only [decodeAudit,Decode,Every,BlockLT,Mixed,PaidLT,CleanLT,EarlierCol,f]

theorem col_congr {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (colGuard E).check R x ↔ (colGuard D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b; rw [EntryLT,EntryLT,e]
  simp only [colGuard,AuditCol,R5WKeys.Flat,EarlierCol,f,e]

abbrev extra (D : Decoder m) := (audit D).and ((decodeAudit D).and (colGuard D))

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WMixedRows.checks D ((extra D).and Q)

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WMixedRows.joint c l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,t,⟨n,v,tape⟩,j⟩ := h j g
  exact ⟨r,s,q,p,d,f,t,⟨(audit_congr B b _).mpr n,(decode_congr B b _).mpr v,(col_congr B b _).mpr tape⟩,j⟩

theorem projects {Q : Extra m} (w : Verified D (checks D Q)) : Verified D (R5WMixedRows.checks D Q) ∧
    Verified D (extra D) ∧ Verified D Q := by
  have sub {P : Extra m} (h : ∀ {M : Type} [LinearOrder M] [Zero M] {Y : Nat → M → M → Prop}
      (B : RawModel Y) (x : M), (checks D Q).check B x → P.check B x) : Verified D P := by
    intro M _ _ Y B i ne e
    obtain ⟨tr,v⟩ := w B i ne e
    exact ⟨tr,fun j l => h _ _ (v j l)⟩
  refine ⟨sub ?_,sub ?_,sub ?_⟩ <;> intro _ _ _ _ B x a
  all_goals obtain ⟨r,s,q,p,d,f,t,⟨n,v,tape⟩,j⟩ := a
  · exact ⟨r,s,q,p,d,f,t,j⟩
  · exact ⟨n,v,tape⟩
  exact j

theorem layer_iff (m k : Nat) (Q : Extra m := R5WSiblings.unitCheck m) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ Verified D (checks D Q) ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,u,v,w,_,_,_,t⟩ := joint c l Q
    exact ⟨E,T,u,v,w,(safe_iff u v).mp (t k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V} {Q : Extra m}

theorem checked (names : BareRun.Named H) (b : Book R H D (checks D Q) d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, Marked R D (d i)) :
    Source R D d ∧ Laws R D d ∧ Decodes R D d ∧ Colours R D d ∧ ∀ i, Q.check R (d i) := by
  obtain ⟨s,_,p⟩ := R5WMixed.source R ok b
  exact ⟨s,laws R names b ad fall (fun i => (p i).2.1.1),decode R names b ad fall
    (fun i => (p i).2.1.2.1),colours D R names b ad fall (fun i => (p i).2.1.2.2),fun i => (p i).2.2⟩
end
end R5WRebase
