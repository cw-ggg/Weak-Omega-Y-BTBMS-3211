import R5KRankBound

/-! Every actual return to the owner is bare. Prove this by tracing the returning
slot alongside its host through each expansion, without a block comparison hypothesis. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def BareAt (a : Nat) (H : Forest) : Prop :=
  retIn_E2 (fun _ J _ _ => J = Tree.empty) a H

def Bare (E : Forest) : Prop := spxAll (AtSlots BareAt) 0 E

variable {A B : Forest} {n : Nat}

theorem bare_iff (E : Forest) : Bare E ↔
    ∀ host ∈ E.entryAddrs, ∀ ret ∈ E.entryAddrs, IsOwnerReturn E host ret →
      (E.heightAt ret).getD Tree.empty = Tree.empty :=
  (spx_ret_iff_E2 (fun _ J _ _ => J = Tree.empty) E).symm

theorem Bare.entry (h : Bare A) {e : EntryAddr} {x : Nat × Forest}
    (he : A.entryAt e = some x) : BareAt (e.col.num 0) x.2 := by
  obtain ⟨_,hc,hi⟩ := Tree.colAt_of_entryAt he
  exact h _ _ hc x (List.mem_of_getElem? hi)

theorem Bare.ordinary (old : Bare A) (src : InL A) (kind : stepKind A = some .ordinary)
    (step : expand A n = some B) : Bare B := by
  obtain ⟨sd,hs⟩ := Option.isSome_iff_exists.mp (stopData_of_stepKind kind (by decide))
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary kind)
  apply (bare_iff B).mpr
  intro host hh ret ht hrtn
  obtain ⟨u,v,j,hu,hv,back,changes,exactEq⟩ := ownerReturn_origin src kind hs hr step hh ht hrtn
  have small : keyWord (relKey (ret.col.num 0) ((B.heightAt ret).getD Tree.empty)) ≤
      keyWord (kappa sd.r (period sd) j (relKey (v.col.num 0) ((A.heightAt v).getD Tree.empty))) := by
    rcases changes with same | ⟨_,_,_,_,eq | ⟨_,_,drop⟩⟩
    · exact (exactEq same).le
    · exact eq.1.le
    · exact (lt_of_firstDec_E3 drop).le
  rw [(bare_iff A).mp old u hu v hv back] at small
  by_contra ne
  exact small.not_gt ((keyWord_lt_iff_D3 _ _).mpr
    (relKey_empty_lt (a := 0) (b := ret.col.num 0) (Forest.empty_lt ne)))

theorem Bare.expand (old : Bare A) (src : InL A) (step : BTBMS.expand A n = some B) : Bare B := by
  by_cases empty : A = Tree.empty
  · subst A; rw [expand_empty] at step; cases step; exact old
  obtain ⟨kind,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome empty src.1 src.2.1)
  cases kind with
  | deletion => rw [expand_deletion hk] at step; cases step; exact spxAll_dropLast old
  | ordinary => exact old.ordinary src hk step
  | special =>
    refine special_slots (P := BareAt) ?_ src hk step old
    rintro a H J ⟨_,_,corr⟩ h
    refine retIn_of_entCorr_E2 corr ?_ h
    intro m X Y rel bare
    change Y = Tree.empty at bare
    rcases rel with ⟨eq,_⟩ | ⟨_,_,hd⟩
    · exact eq.trans bare
    · exact spx_le_empty ((decAt_lt hd).le.trans bare.le)

theorem child_bare (k : Nat) : Bare (child k) := by
  refine child_slots (P := BareAt) ?_ ?_
  · intro a; unfold BareAt retIn_E2 Tree.empty; refine spxAll_node.mpr ?_; simp
  · unfold BareAt retIn_E2
    refine initial_bare k _ _ ?_
    simp [pairRow]

theorem descendant_bare {k : Nat} {ns : List Nat} (hist : ns.foldlM paperOp (child k) = some B) :
    Bare B :=
  (paper_induction (P := Bare) (fun h => h.expand) (child_spec k).2.1 (child_bare k) hist).2

end R5KRank
