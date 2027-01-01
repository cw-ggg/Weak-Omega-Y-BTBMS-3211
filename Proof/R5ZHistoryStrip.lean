import R5ZHistoryDirect
/-! `finish(...,false)` 的同层回退。非末路、非相邻或字面不同的回复均不可删。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {A P R T U : Stack} {c d : Column} {F : Forest}

def Active (A P : Stack) (c : Column) := Public ((A ++ P) ++ [c]) (A.length + P.length)

def Forced (A P : Stack) (c d : Column) := Active A P c ∧ nextMin (A.length+P.length) c = some d

def Pop (A R : Stack) := ∃ P c d, R = (P ++ [c]) ++ [d] ∧ Forced A P c d

inductive Strips (A : Stack) : Stack → Stack → Prop where
  | done {R : Stack} : ¬Pop A R → Strips A R R
  | trim {P T : Stack} {c d : Column} : Forced A P c d → Strips A (P ++ [c]) T →
      Strips A ((P ++ [c]) ++ [d]) T

theorem strips (A R : Stack) : ∃ T, Strips A R T := by
  induction R using List.reverseRecOn with
  | nil => exact ⟨_,.done (by simp [Pop])⟩
  | append_singleton R d ih =>
    by_cases h : Pop A (R ++ [d])
    · obtain ⟨P,c,d',e,f⟩ := h
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      obtain ⟨T,t⟩ := ih;exact ⟨T,.trim f t⟩
    exact ⟨_,.done h⟩

theorem Strips.unique (h : Strips A R T) (k : Strips A R U) : T = U := by
  induction h generalizing U with
  | done stop =>
    cases k with
    | done => rfl
    | trim f _ => exact (stop ⟨_,_,_,rfl,f⟩).elim
  | @trim P T c d f _ ih =>
    generalize e : P ++ [c] ++ [d] = B at k
    cases k with
    | done stop => exact (stop ⟨_,_,_,e.symm,f⟩).elim
    | trim _ y =>
      have q := (List.append_singleton_inj.mp e).1
      exact ih (q.symm ▸ y)

theorem Strips.prefix (h : Strips A R T) : T <+: R := by
  induction h with
  | done => exact List.prefix_refl _
  | trim _ _ ih => exact ih.trans (List.prefix_append _ _)

theorem Strips.nonempty (h : Strips A R T) (a : R ≠ []) : T ≠ [] := by
  induction h with
  | done => exact a
  | trim _ _ ih => exact ih (by simp)

theorem Forced.next (f : Forced A P c d) : Active A (P ++ [c]) d := by
  have h := (Agree.refl _).public_tail (by simp : A.length + P.length < (A ++ P ++ [c]).length) f.1 [d]
  rw [Active,← List.append_assoc,List.length_append,List.length_singleton,← Nat.add_assoc]
  apply Walk.next (Nat.lt_succ_self _) _ h
  rw [PhysBT.send,if_neg (lt_irrefl _),PhysBT.read,List.getElem?_append_right
    (by simp [Nat.add_assoc] : (A ++ P ++ [c]).length ≤ A.length+P.length+1),List.length_append,List.length_append,
    List.length_singleton,Nat.sub_self]
  exact next_public f.2

theorem Forced.back (f : Forced A P c d) (h : Horizontal A (P ++ [c]) d F) :
    Horizontal A P c F := by
  cases h with
  | off m => exact absurd f.next m
  | on =>
    have y : complete A.length (P ++ [c]) d = complete A.length P c := by
      rw [complete,complete,close_eq _ c,f.2,List.length_append,List.length_singleton,← Nat.add_assoc,
        List.append_assoc (P ++ [c])]
      rfl
    rw [y];exact .on f.1

def Started (A R : Stack) (F : Forest) := ∃ P c, R = P ++ [c] ∧ Horizontal A P c F

theorem Strips.restore (h : Strips A R T) (start : Started A R F) : Started A T F := by
  induction h with
  | done => exact start
  | trim f _ ih =>
    obtain ⟨_,_,e,k⟩ := start
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
    exact ih ⟨_,_,rfl,f.back k⟩

theorem start_local (h : Local A (P ++ [c])) : Started A (P ++ [c]) (forest (P ++ [c])) := by
  refine ⟨P,c,rfl,?_⟩
  by_cases b : Active A P c
  · have eq : complete A.length P c = forest (P ++ [c]) := by
      rw [complete,close_eq]
      cases e : nextMin (A.length+P.length) c with
      | none => rw [List.append_nil]
      | some a =>
        obtain ⟨_,_,f,_⟩ := h P c [] a rfl (by rw [← List.append_assoc];exact b) e
        contradiction
    exact eq ▸ Horizontal.on b
  exact .off b

end R5Z.History
