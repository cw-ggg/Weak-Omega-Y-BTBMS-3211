import R5WInternalGraphs

/-! The local tests do not enforce ancestry, even strictly inside the interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WModelReview
open R5WCode R5WInternal R5WColors R4Validity BTBMS BTBMS.Scan BTBMS.Closure
open TBMS.Native TBMSY.BTBMS.NER Encodable Denumerable OneY.PairPTO.ACA R5KProgram

def gap : Forest := .node [[], [], [(0,.empty)]]

theorem no_ancestor : ¬ CondA gap := by
  intro a
  let c : ColAddr := ⟨[],2⟩
  have hc : c ∈ gap.colAddrs := (Tree.mem_colAddrs_iff gap c).mpr (by decide +revert)
  have h : Path gap (actualKeys gap) c (cutQuery (actualKeys gap c) 0) 1 0 :=
    a c hc 0 0 (by rfl)
  rcases h.cases_head with e | ⟨_,⟨o,p,q⟩,_⟩
  · contradiction
  change some (⟨[],1⟩ : ColAddr) = some o at p
  obtain rfl := Option.some.inj p
  change ((([] : BTBMS.Column)[cursor _ _]?).map Prod.fst) = some _ at q
  simp at q

theorem no_generation : ¬ TBMSY.BTBMS.NER.Raw.Generated (enc gap) := by
  intro g
  obtain ⟨x,h,e⟩ := (generated_iff _).mp g
  obtain rfl := enc_injective e
  exact no_ancestor (std_inL h).2.2.2.1

theorem gap_allowed (m : Nat) : allowed m (encode (enc gap)) := by
  have low : BTBMS.relKey 2 Tree.empty < R5WColors.cap (m+1) := by
    rw [← stack_key 2, BTBMS.relKey_lt_iff]
    exact Forest.empty_lt (by simp [stack,Tree.empty])
  have ok := (slot_iff m 2 (0,Tree.empty)).mpr ⟨⟨by decide,by simp [Tree.empty,Tree.cols]⟩,low⟩
  rw [allowed,ofNat_encode,rows_eq,columns]
  have empty : rows Expr.nil = [] := by rw [rows_eq]; rfl
  simp [gap,Tree.cols,entries,cell,enc_empty,empty,rowOK,R5WCode.ordered,R5WCode.shift] at ok ⊢
  exact ok

theorem in_interval (m : Nat) : ExprLt .nil (enc gap) ∧ ExprLt (enc gap) (WeakE.Fn m) := by
  rw [← enc_empty,← enc_top,lt_iff,lt_iff]
  exact ⟨Forest.empty_lt (by simp [gap,Tree.empty]),by rfl⟩

theorem physical_not_marked {m : Nat} (D : Decoder m) (T : BitTest (good m)) :
    let x := encode (enc gap)
    Audit StdM D T x ∧ Physical StdM m x ∧ ¬Marked StdM D x := by
  have audit := (audit_std D T _).mpr (gap_allowed m)
  refine ⟨audit,R5WInternal.physical StdM D T audit,?_⟩
  rintro ⟨a,_,i,ne,t,z⟩
  have v : D.vertex standard (encode (enc gap)) :=
    ⟨a,i,mt (StdM.zero_graph _ _).mp ne,t,(value_graph D StdM _ _).mpr z.symm⟩
  have path := (D.vertex_std _).mp v
  rw [ofNat_encode] at path
  obtain ⟨x,e,g,_⟩ := descendants path
  exact no_generation ((generated_iff _).mpr ⟨x,g,e⟩)
end R5WModelReview
