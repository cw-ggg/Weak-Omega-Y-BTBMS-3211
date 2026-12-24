import R5WHistoryTrace

/-! Strengthening the history test preserves standard validation and only
shrinks the projected nonstandard domain. All tested programs precede the model. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode TBMS.Native WeakE Encodable Denumerable OneY.PairPTO.ACA
open R5KProgram OmegaY.PTO.Gap Thin Reduct
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) {m k : Nat} (D : Decoder m)

structure Extra (m : Nat) where
  check : Raw.Pred
  pr : Raw.PRPred check
  std : ∀ x, Relation.TransGen TBMSY.BTBMS.NER.Raw.Step x (Fn m) → check StdM (encode x)

variable (Q : Extra m)

def Checked (i : N) := Trace R D i ∧
  ∀ j < time R i, Q.check R (R.right (atTime R m i (R.S j)))

theorem checked_pr : Raw.PRPred (fun A i => Checked A D Q i) := by
  have v := (frame_pr m).comp (Raw.PR.id.left.pair Raw.PR.id.right.succ)
  refine ((trace_pr D).and ((Q.pr.pre v.right).allBound time_pr)).of_iff ?_
  intro M _ _ V A i
  simp only [Checked,atTime,A.left_pair,A.right_pair]

theorem checked_std {i : Nat} (ne : i ≠ 0) (h : carrier m (check m) i) : Checked StdM D Q i := by
  refine ⟨trace_std D ne h,?_⟩
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp h
  have walk : TBMSY.BTBMS.NER.Raw.walk (Fn m) (script i) = some x := by
    cases i with
    | zero => contradiction
    | succ i =>
      rw [R5WCode.read] at e
      obtain ⟨y,g,u⟩ := Option.bind_eq_some_iff.mp e
      split at u <;> cases u
      exact g
  rw [time,compute_std]
  intro j lt
  obtain ⟨a,b,ea,eb,nz,step,_,_⟩ := prefix_step walk lt
  change TBMSY.BTBMS.NER.Raw.walk _ (List.take (StdM.S j) _) = _ at eb
  rw [frame_std,StdM.right_pair,eb,Option.getD_some]
  exact Q.std b (.head' ⟨nz,_,step⟩ (TBMSY.BTBMS.NER.Raw.walk_path ea))

def Verified := ∀ {M : Type} [LinearOrder M] [Zero M] {V : Nat → M → M → Prop}
    (A : RawModel V) (i : M), i ≠ A.zero → V (indexOf D.history.program) i i → Checked A D Q i

theorem tighten {T : BitTest (good m)} (c : Certified D T) (line : D.Linear) :
    ∃ E : Decoder m, E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      Certified E T ∧ E.Linear ∧ Verified E Q ∧ ∀ k, D.SafeWords k → E.SafeWords k := by
  have old := call_pr _ D.history.bounded Raw.PR.id.left Raw.PR.id.left
  have ok := (Raw.PR.id.left.eq Raw.PR.zero).neg.imp ((checked_pr D Q).pre Raw.PR.id.left)
  obtain ⟨b,h⟩ := Finite.uniformTest (r := fun i _ => carrier m (check m) i) (old.and ok) (by
    intro i j
    change (standard _ (StdM.left (StdM.pair i j)) (StdM.left (StdM.pair i j)) ∧
      (StdM.left (StdM.pair i j) ≠ StdM.zero → Checked StdM D Q (StdM.left (StdM.pair i j)))) ↔ _
    rw [StdM.left_pair,D.history.std]
    exact and_iff_left_of_imp fun v ne => checked_std D Q ne v)
  let E := { D with history := b }
  refine ⟨E,rfl,rfl,rfl,c,line,?_,?_⟩
  · intro M _ _ V A i ne u
    have a := (h A i i).mp u
    rw [A.left_pair] at a
    exact a.2 ne
  intro k safe U V M W
  obtain ⟨l,t,⟨A⟩⟩ := arithmetic M.toHeadData
  have small (x) (v : E.vertex W x) : D.vertex W x := by
    obtain ⟨a,i,n,u,p⟩ := v
    have e := (h A i i).mp u
    rw [A.left_pair] at e
    exact ⟨a,i,n,e.1,p⟩
  rintro ⟨B,r,p⟩
  refine safe V M ⟨B,r,fun i => ?_⟩
  obtain ⟨x,a,u,j,y,v,w,d,e,f⟩ := p i
  exact ⟨x,a,u,j,y,v,w,small _ d,small _ e,f⟩

theorem available : ∃ (D : Decoder m) (T : BitTest (good m)),
    Certified D T ∧ D.Linear ∧ Verified D Q := by
  obtain ⟨D,T,c,l⟩ := R5WInternal.available m
  obtain ⟨E,_,_,_,a,b,d,_⟩ := tighten D Q c l
  exact ⟨E,T,a,b,d⟩

theorem layer_iff (k : Nat) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ Verified D Q ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,_,_,_,a,b,d,s⟩ := tighten D Q c l
    exact ⟨E,T,a,b,d,(safe_iff a b).mp (s k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩
end
end R5WHistory
