import R5ZChainZeroTrack

/-! 任意远裸控制的原生拼接，公开壳、保留头和全部平移列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment
noncomputable section
variable {g j : ℕ} {z y x t : Cut} {b : Expr} {cs : List Column}

variable {i u r d n : ℕ} {c a : Column} {es : List Entry}

def burst (r d : ℕ) (a : Column) (es : List Entry) (cs : List Column) (i : ℕ) :=
  Column.ofEntries ((raiseColumn r (i*d) a).entries ++ es.map (fun e => (e.1,raise r ((i+1)*d) e.2))) ::
  cs.map (raiseColumn r ((i+1)*d))

theorem loops (r d : ℕ) (a : Column) (es : List Entry) (cs : List Column) (j n : ℕ) :
    loop ⟨r,r+d,a,0,false⟩ ((Expr.ofColumns cs).snoc (a.snoc r .nil)) es j n =
      (List.range' j n).flatMap (burst r d a es cs) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,List.range'_succ,List.flatMap_cons]
    simp [burst,prepend,replace,raised_entries,raised_columns,TBMSY.Band.list_columns]

def packets (b : Expr) (a : Column) (r : ℕ) (c : Column) (n : ℕ) :=
  let d := b.columns.length+1-r
  (List.range n).flatMap (burst r d a (retain r d c.entries a.entries) (b.columns.drop r))

theorem cut (p : 0 < r) (f : b.columns[r-1]? = some c) (a : Column) (n : ℕ) :
    Raw.fs (b.snoc (a.snoc r .nil)) n = some (Expr.ofColumns (b.columns ++ packets b a r c n)) := by
  have l := (List.getElem?_eq_some_iff.mp f).1
  let d := b.columns.length+1-r
  let u := a.snoc r .nil
  have w : b.columns.length+1 = r+d := by unfold d;omega
  have e : Expr.ofColumns ((b.snoc u).columns.drop r) = (Expr.ofColumns (b.columns.drop r)).snoc u := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length (by omega),Expr.columns,TBMSY.Band.list_columns]
  have h : (b.snoc u).columns[r-1]? = some c := by rw [Expr.columns,List.getElem?_append_left l,f]
  rw [Raw.fs,run,Nat.zero_add,locate,w]
  change splice 0 (b.snoc u) ⟨r,r+d,a,0,false⟩ n = _
  have ok : ¬(r ≤ 0 ∨ 0+(b.snoc u).columns.length < r ∨ r+d ≤ r) := by
    rw [Expr.columns,List.length_append];omega
  simp only [splice,ok,ite_false,Nat.sub_zero,h,Option.getD_some,e,Nat.add_sub_cancel_left]
  rw [if_neg (by simp),replace,fixed0,packets,List.range_eq_range']
  exact congrArg (fun l => some (Expr.ofColumns (b.columns ++ l))) (loops r d a _ _ 0 n)

theorem count_packets (p : r ≤ b.columns.length) (a c : Column) (n : ℕ) :
    (packets b a r c n).length = n*(b.columns.length+1-r) := by
  induction n with
  | zero => simp [packets]
  | succ n ih =>
    rw [packets,List.range_succ,List.flatMap_append,List.length_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,burst,List.length_cons,List.length_map,List.length_drop,Nat.succ_mul]
    dsimp only [packets] at ih;rw [ih];omega
end
end R5ZChain.HZY.Zero
