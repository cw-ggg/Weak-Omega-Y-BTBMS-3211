import R5WKeysMixed
import R5WFreezeAudit
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g : Raw.Func}

open R5WMixed
open R5WPool R5WMixed R5WHistory R5KProgram

def Equal (x y : N) := ∀ i < len R (layer R x), present R x i → present R y i ∧ value R x i = value R y i

theorem equal_pr : R5WInternal.Reads (fun A => Equal A) := by
  intro _ _ a b
  have x := a.comp Raw.PR.id.left
  have y := b.comp Raw.PR.id.left
  have i := Raw.PR.id.right
  have h := (present_pr x i).imp ((present_pr y i).and ((value_pr x i).eq (value_pr y i)))
  refine (h.allBound (len_pr a.left.left)).of_iff ?_
  intro M _ _ V B z
  simp only [Equal,layer,B.left_pair,B.right_pair]

def Total (u : N) := All R u fun x => All R u fun y =>
  Before R D x y ∨ Before R D y x ∨ Equal R x y ∧ Equal R y x

theorem total_pr : Raw.PRPred (fun A u => Total A D u) := by
  have x := Raw.PR.id.left.right
  have y := Raw.PR.id.right
  have h := (before_pr D x y).or ((before_pr D y x).or ((equal_pr x y).and (equal_pr y x)))
  refine (all_pr Raw.PR.id (all_pr Raw.PR.id.left h)).of_iff ?_
  intro M _ _ V B z
  simp only [Total,All,B.left_pair,B.right_pair]

theorem equal_std {x y : ℕ} (h : R5WMixed.text x = R5WMixed.text y) : Equal StdM x y := by
  intro i _ p
  have e := congrFun (congrArg ofLex h) i
  by_cases q : present StdM y i
  · simp only [R5WMixed.text,ofLex_toLex,if_pos p,if_pos q,WithBot.coe_eq_coe] at e
    exact ⟨q,by simpa only [encode_ofNat] using congrArg encode e⟩
  simp [R5WMixed.text,p,q] at e

theorem total_std (u : ℕ) : Total StdM D u := by
  intro x _ a _ i h y _ b _ j l
  rw [before_std D _ _ _ _ _ _ l,before_std D _ _ _ _ _ _ h]
  rcases lt_trichotomy (R5WMixed.text (site StdM x a i)) (R5WMixed.text (site StdM y b j)) with p|p|p
  · exact .inl p
  · exact .inr (.inr ⟨equal_std p,equal_std p.symm⟩)
  exact .inr (.inl p)

def extra : Extra m := (R5WKeys.audit D).and
  ⟨fun B => Total B D,total_pr D,fun _ _ => total_std D _⟩

theorem extra_congr {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (extra E).check R x ↔ (extra D).check R x := by
  have g : EntryLT R E = EntryLT R D := by funext a b;rw [EntryLT,EntryLT,e]
  simp only [extra,Extra.and,R5WKeys.audit,Guard,Rule,Flat,R5WBlocks.EarlierCol,e,g,Total,before_congr R D e]

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) := R5WFreeze.full D ((extra D).and Q)

variable {D} {T : BitTest (good m)}

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WFreeze.joint c l ((R5WChanges.edge m).and ((extra D).and Q))
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,α,β,γ,δ,ε,ζ⟩ := h j g
  exact ⟨r,s,q,p,d,f,n,α,β,γ,δ,(extra_congr B D b _).mpr ε,ζ⟩
end
end R5WKeys
