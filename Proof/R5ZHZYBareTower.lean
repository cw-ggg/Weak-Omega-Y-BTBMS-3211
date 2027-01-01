import R5ZHZYMountainJoint
import R5ZHZYPhys
/-! 裸尾的第二步。嵌套层的第二头始终指向原来的前列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYBare
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R4Validity (enc col cell)
open R5ZFullPairRank (dst array stripe bare_rows)
open R5PointAnchor (code child)
open R5TriProbe (R)
open KCheck.UnderK.Second (bare)
noncomputable section

def A (n : ℕ) := child (dst 0 false) n

def stack (n j m : ℕ) : BTBMS.Forest :=
  Nat.rec (motive := fun _ => ℕ → BTBMS.Forest) (fun _ => .empty)
    (fun _ prev i => .node [[(n+1+i,.empty),(n,prev (i+1))]]) m j

theorem stack_zero (n j : ℕ) : stack n j 0 = .empty := rfl

theorem stack_succ (n j k : ℕ) : stack n j (k+1) =
    .node [[(n+1+j,.empty),(n,stack n (j+1) k)]] := rfl

def tip (n : ℕ) (c : BTBMS.Column) : BTBMS.Forest :=
  .node ((array 0 0 n).cols ++ [c])

def tower (n m : ℕ) := tip n [(n,stack n 0 m)]

theorem rawA (n : ℕ) : (A n).val.val = array 0 0 n := bare_rows 0 n

theorem len (n : ℕ) : (code (A n)).columns.length = n+1 :=
  R5ZHZYMountain.array_size (rawA n)

theorem tip_enc (n : ℕ) (c : BTBMS.Column) : enc (tip n c) = (code (A n)).snoc (col c) := by
  rw [code,rawA,tip,array,BTBMS.Tree.cols,R4Validity.enc_snoc]

theorem next (n : ℕ) : (A (n+1)).val.val = tip n (stripe 0 0 n) := by
  rw [rawA,tip,array,array,BTBMS.Tree.cols,List.range_succ,List.map_append,List.map_singleton];rfl

theorem code_succ (n : ℕ) : code (A (n+1)) =
    (code (A n)).snoc (.snoc .nil (n+1) (.snoc .nil ((bare (n+2)).snoc (n+2) .nil))) := by
  unfold code;rw [next,tip_enc]
  simp only [stripe,Nat.zero_add,List.replicate_one,List.replicate_zero,List.append_nil,R5ZFullPairRank.pair,
    col,cell,R4Validity.enc_node,R4Validity.enc_empty,List.map_cons,List.map_nil];rfl

theorem live (n : ℕ) : R5PointAnchor.Live (code (A (n+1))) := ⟨_,_,_,_,code_succ n⟩

theorem loop_formula (u j m : ℕ) :
    Expr.ofColumns (loop (R4Lower.mark (u+1) 0 (bare (u+2)) (u+1)) .nil
      [(u+1,R4Lower.ctrl (u+1) 0 (bare (u+2)) (u+1))] j m) = enc (stack u j m) := by
  induction m generalizing j with
  | zero => rw [stack_zero,R4Validity.enc_empty];rfl
  | succ m ih =>
    rw [loop,stack_succ,R4Validity.enc_node]
    simp only [col,cell,List.map_cons,List.map_nil,R4Validity.enc_empty]
    have e : bump (u+2) (j * (R4Lower.addr (u+1) 0 - (u+2))) (u+2) = u+1+j+1 := by
      simp [bump,R4Lower.addr];omega
    rw [←ih]
    simp only [prepend,R4Lower.mark,if_true,bare,Column.entries,List.map_cons,List.map_nil,
      List.nil_append,List.cons_append,raised,raise,e]
    rfl

theorem expand_stack (n m : ℕ) : (child (A (n+1)) m).val.val = tower n m := by
  let u := n+1
  let f : R4Lower.Frame := ⟨code (A n),.nil,u⟩
  let s := bare (u+1)
  let h := R4Lower.ctrl u 0 s u
  let c := Column.snoc .nil u h
  have sh : R4Lower.Shell u s := R4Lower.Shell.one u
  have first : R4Lower.First c u := ⟨h,[],rfl,_,[],.nil,[(u+1,.nil)],rfl,rfl⟩
  have width : f.b.columns.length = u := len n
  have idx : (f.put h).columns[u]? = some c := by
    change (f.b.columns ++ [c])[u]? = some c
    rw [←width,List.getElem?_concat_length]
  have aft : Expr.ofColumns ((f.put h).columns.drop (u+1)) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [R4Lower.Frame.put,Expr.columns,width])];rfl
  have step := R4Lower.fs_loop (j:=0) width sh le_rfl idx (R4Lower.retain_all sh first _ _) aft
    (.inr (by simp [c,Column.entries])) m
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [code_succ,tower,tip_enc]
  simp only [col,cell,List.map_cons,List.map_nil,←loop_formula]
  exact step

theorem second (n m : ℕ) : BTBMS.expand (array 0 0 (n+1)) m = some (tower n m) := by
  have h := R5PointAnchor.expand (A (n+1)) m
  rw [expand_stack,rawA] at h
  exact h
end
end R5ZHZYBare
