import R5WMixedIssue
import R5WMixedRowsLaws

/-! Combine the physical, branch, mixed order, and pair guards in one history test. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WMixedRows
open R5WInternal R5WCode R5WBlocks R5WBranches R5WPool OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WHistory Function R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m k : Nat} {D : Decoder m} {T : BitTest (good m)}

theorem audit_congr {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (audit E).check R x ↔ (audit D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b; rw [EntryLT,EntryLT,e]
  simp only [audit,Check,Weak,Split,Less,R5WMixed.lt_congr R D e,CleanLT,EarlierCol,f]

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WMixed.checks D ((audit D).and Q)

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WMixed.joint c l ((audit D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,j⟩ := h j g
  exact ⟨r,s,q,p,d,f,(audit_congr B b _).mpr n,j⟩

theorem projects {Q : Extra m} (w : Verified D (checks D Q)) : Verified D (R5WBranches.checks D) ∧
    Verified D (R5WMixed.audit D) ∧ Verified D (audit D) ∧ Verified D Q := by
  have sub {P : Extra m} (h : ∀ {M : Type} [LinearOrder M] [Zero M] {Y : Nat → M → M → Prop}
      (B : RawModel Y) (x : M), (checks D Q).check B x → P.check B x) : Verified D P := by
    intro M _ _ Y B i ne e
    obtain ⟨tr,v⟩ := w B i ne e
    exact ⟨tr,fun j l => h _ _ (v j l)⟩
  refine ⟨sub ?_,sub ?_,sub ?_,sub ?_⟩ <;> intro _ _ _ _ B x a
  all_goals obtain ⟨r,s,q,p,d,f,n,j⟩ := a
  · exact ⟨r,s,q,p,d⟩
  · exact f
  · exact n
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
end
end R5WMixedRows
