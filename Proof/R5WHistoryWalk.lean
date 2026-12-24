import R5WInternalGraphs

/-! Read the nonempty list in a positive weak history, including its first index.
The final ledger is a separate component of the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WHistory
open R5WInternal R5WCode TBMS.Native TBMSY.BTBMS.NER WeakE Encodable Denumerable
open OneY.PairPTO.ACA
noncomputable section

def script (i : Nat) : List Nat :=
  let a := ofNat Data (i-1)
  a.1 :: a.2.1

theorem script_pr : Primrec script := by
  have a := (Primrec.ofNat Data).comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  exact Primrec.list_cons.comp (Primrec.fst.comp a) (Primrec.fst.comp (Primrec.snd.comp a))

theorem script_record (k w : Nat) (l : List Nat) : script (record k l w) = k :: l := by
  simp only [script,record,Nat.add_sub_cancel,ofNat_encode]

def time : Raw.Func := compute (fun i => (script i).length) (Primrec.list_length.comp script_pr)

def pred : Raw.Func := compute (fun i => i-1) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))

def snapshot (m z : Nat) :=
  let l := script z.unpair.1
  let j := z.unpair.2
  Nat.pair (encode (l.drop j)) (encode ((Raw.walk (Fn m) (l.take j)).getD .nil))

theorem snapshot_pr (m : Nat) : Primrec (snapshot m) := by
  have l := script_pr.comp (Primrec.fst.comp Primrec.unpair)
  have j := Primrec.snd.comp Primrec.unpair
  have out := R5KProgram.pr_walk.comp (Primrec.const (Fn m)) (Primrec.list_take.comp j l)
  exact Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.list_drop.comp j l))
    (Primrec.encode.comp (Primrec.option_getD.comp out (Primrec.const Expr.nil)))

def frame (m : Nat) : Raw.Func := compute (snapshot m) (snapshot_pr m)

def basic : Raw.Func := compute (fun z => encode (Raw.fs (ofNat Expr z.unpair.1) z.unpair.2))
  (Primrec.encode.comp (R5KProgram.pr_fs.comp ((Primrec.ofNat Expr).comp
    (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair)))

theorem time_pr : Raw.PR time := compute_pr _ _
theorem pred_pr : Raw.PR pred := compute_pr _ _
theorem frame_pr (m : Nat) : Raw.PR (frame m) := compute_pr _ _
theorem basic_pr : Raw.PR basic := compute_pr _ _

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

def origin (m : Nat) := R.S (R.pair (R.S (R.pair R.zero R.zero))
  (R.S (R.pair R.zero (R.pair (R.S R.zero) (cap R (R.S R.zero) (m+1))))))

theorem origin_pr (m : Nat) : Raw.PR (fun R _ => origin R m) := by
  have z := Raw.PR.zero
  exact ((z.pair z).succ.pair (z.pair (z.succ.pair (cap_pr (m+1) z.succ))).succ).succ

theorem origin_std (m : Nat) : origin StdM m = encode (Fn m) := by
  unfold origin
  rw [cap_std,← R5WColors.enc_top,R5WColors.top,R4Validity.enc_node]
  rfl

def atTime (m : Nat) (i j : N) := frame m R (R.pair i j)

def run (x n : N) := basic R (R.pair x n)

theorem frame_std (m i j : Nat) : atTime StdM m i j = StdM.pair (encode ((script i).drop j))
    (encode ((Raw.walk (Fn m) ((script i).take j)).getD .nil)) := by
  rw [atTime,frame,compute_std,snapshot,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair]

theorem run_std {x y : Expr} {n : Nat} (a : Raw.fs x n = some y) :
    run StdM (encode x) n = StdM.S (encode y) := by
  rw [run,basic,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode,a];rfl

theorem walk_append (x : Expr) (l s : List Nat) :
    Raw.walk x (l ++ s) = (Raw.walk x l).bind (fun y => Raw.walk y s) := by
  induction l generalizing x with
  | nil => rw [List.nil_append,Raw.walk,Option.bind_some]
  | cons k l ih =>
    rw [List.cons_append,Raw.walk,Raw.walk]
    split
    · rfl
    rw [Option.bind_assoc];exact congrArg (Option.bind _) (funext fun y => ih y)

theorem prefix_step {m : Nat} {l : List Nat} {u : Expr} (h : Raw.walk (Fn m) l = some u)
    {j : Nat} (lt : j < l.length) :
    ∃ x y, Raw.walk (Fn m) (l.take j) = some x ∧ Raw.walk (Fn m) (l.take (j+1)) = some y ∧
      x ≠ .nil ∧ Raw.fs x l[j] = some y ∧ ExprLt y x ∧ allowed m (encode y) := by
  have a := h
  conv_lhs at a => rw [← List.take_append_drop j l,walk_append,List.drop_eq_getElem_cons lt]
  obtain ⟨x,hx,b⟩ := Option.bind_eq_some_iff.mp a
  rw [Raw.walk] at b
  split at b
  · contradiction
  next ne =>
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp b
    have e : Raw.Step y x := ⟨ne,_,hy⟩
    have path := Raw.walk_path hx
    obtain ⟨k,hk⟩ := generatedFn m
    obtain ⟨_,w⟩ := total_check m y (.head' e path)
    simp only [check,Bool.and_eq_true] at w
    refine ⟨x,y,hx,?_,ne,hy,R4Validity.fs_lt ⟨k,path.trans hk⟩ ne hy,?_⟩
    · rw [List.take_succ_eq_append_getElem lt,walk_append,hx,Option.bind_some,Raw.walk,if_neg ne,
        hy,Option.bind_some,Raw.walk]
    rw [allowed,ofNat_encode];exact w.2
end
end R5WHistory
