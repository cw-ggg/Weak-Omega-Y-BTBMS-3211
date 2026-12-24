import R5WHistoryWalk

/-! Every transition consumes exactly one index, succeeds at the fixed basic
sequence program, and passes the same word test as the endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode TBMS.Native WeakE Encodable Denumerable OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) {m : Nat} (D : Decoder m)

def ledger : Raw.Func := compute (fun x => encode (rows (ofNat Expr x)))
    (Primrec.encode.comp (pr_rows.comp (Primrec.ofNat Expr)))

theorem ledger_pr : Raw.PR ledger := compute_pr _ _

def Transition (u v : N) :=
  let x := R.right u
  let y := R.right v
  let n := R.left (pred R (R.left u))
  R.left u = R.S (R.pair n (R.left v)) ∧ x ≠ R.zero ∧ run R x n = R.S y ∧
    Core R D x ∧ W (indexOf D.audit.program) y y ∧ W (indexOf D.compare.program) y x

def Trace (i : N) :=
  let t := time R i
  let a := pred R i
  let z := value D R i
  let l := R.S (R.pair (R.left a) (R.left (R.right a)))
  R.zero < t ∧ i = R.S a ∧ R.right (R.right a) = ledger R z ∧
    atTime R m i R.zero = R.pair l (origin R m) ∧ atTime R m i t = R.pair R.zero z ∧
    ∀ j < t, Transition R D (atTime R m i j) (atTime R m i (R.S j))

theorem transition_pr {f g : Raw.Func} (a : Raw.PR f) (b : Raw.PR g) :
    Raw.PRPred (fun A i => Transition A D (f A i) (g A i)) := by
  have n := (pred_pr.comp a.left).left
  exact (a.left.eq (n.pair b.left).succ).and ((a.right.eq Raw.PR.zero).neg.and
    (((basic_pr.comp (a.right.pair n)).eq b.right.succ).and ((core_pr D a.right).and
    ((call_pr _ D.audit.bounded b.right b.right).and (call_pr _ D.compare.bounded b.right a.right)))))

theorem trace_pr : Raw.PRPred (fun A i => Trace A D i) := by
  have x := Raw.PR.id
  have z := Raw.PR.zero
  have p := frame_pr m
  have l := (pred_pr.left.pair pred_pr.right.left).succ
  have init := (p.comp (x.pair z)).eq (l.pair (origin_pr m))
  have final := (p.comp (x.pair time_pr)).eq (z.pair (value_pr D))
  have step := (transition_pr D (p.comp (x.left.pair x.right))
    (p.comp (x.left.pair x.right.succ))).allBound time_pr
  refine ((z.lt time_pr).and ((x.eq pred_pr.succ).and
    ((pred_pr.right.right.eq (ledger_pr.comp (value_pr D))).and (init.and (final.and step))))).of_iff ?_
  intro M _ _ V A i
  simp only [Trace,atTime,A.left_pair,A.right_pair]

theorem pred_std (i : Nat) : pred StdM (StdM.S i) = i := by rw [pred,compute_std];rfl

theorem transition_std {i : Nat} {u : Expr} (h : TBMSY.BTBMS.NER.Raw.walk (Fn m) (script i) = some u)
    {j : Nat} (lt : j < (script i).length) :
    Transition StdM D (atTime StdM m i j) (atTime StdM m i (StdM.S j)) := by
  obtain ⟨x,y,ex,ey,ne,s,l,a⟩ := prefix_step h lt
  have tail : encode ((script i).drop j) = StdM.S (StdM.pair (script i)[j]
      (encode ((script i).drop (StdM.S j)))) := by rw [List.drop_eq_getElem_cons lt];rfl
  change TBMSY.BTBMS.NER.Raw.walk _ (List.take (StdM.S j) _) = _ at ey
  simp only [frame_std,ex,ey,Option.getD_some,Transition,StdM.left_pair,StdM.right_pair,
    tail,pred_std,run_std s,D.audit.std,D.compare.std,precedes,ofNat_encode]
  exact ⟨trivial,fun e => ne (encode_injective (show encode x = encode Expr.nil from e)),
    trivial,core_std D _,a,l⟩

theorem trace_std {i : Nat} (hi : i ≠ 0) (ok : carrier m (check m) i) : Trace StdM D i := by
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨k,l,w,rfl⟩ : ∃ k l w, record k l w = i := by
    cases i with
    | zero => contradiction
    | succ i =>
      let p := ofNat Data i
      exact ⟨p.1,p.2.1,p.2.2,congrArg Nat.succ (encode_ofNat (α := Data) i)⟩
  obtain ⟨walk,ledgerOK⟩ := read_record.mp h
  have a : pred StdM (record k l w) = StdM.pair k (StdM.pair (encode l) w) := pred_std _
  have t : time StdM (record k l w) = (k::l).length := by rw [time,compute_std,script_record]
  have z : value D StdM (record k l w) = encode u := by rw [value_std,R5WCode.physical,word_eq h]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ledgerOK
  simp only [Trace,a,t,z,StdM.left_pair,StdM.right_pair]
  refine ⟨Nat.succ_pos _,rfl,?_,?_,?_,?_⟩
  · rw [ledger,compute_std,ofNat_encode];exact ledgerOK.1.symm
  · rw [frame_std,script_record,origin_std];rfl
  · rw [frame_std,script_record,List.drop_length,List.take_length,walk];rfl
  intro j lt
  apply transition_std D (u := u)
  · rw [script_record];exact walk
  · rw [script_record];exact lt
end
end R5WHistory
