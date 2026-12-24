import R4Write
import R4LowerShape
import R4PrefixInner

/-! A direct uniform split from `(D,⋆)` to `(D,0)` at the first head, D positive. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace WeakE.Cover.Write.Seed
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open LetterHeight (shell pile pile_length)

open R4Prefix (Ctx generated inner_erase)
open R4Lower (Frame ctrl)

abbrev Steps := Relation.ReflTransGen Raw.Step

def outer (P : Column) (h : Expr) := one.snoc (P.snoc 1 h)
def fin (d : Nat) := (pile 1 d).snoc (two 2 1)

theorem active (P : Column) (h : Expr) : outer P h ≠ .nil := by simp [outer]

private theorem addr (j : Nat) : 2 + (pile 1 j).columns.length + 1 = j+3 := by simp; omega

/-- The query matches the first bare `2`. Only the second donor head remains. -/
theorem inner_drop (j : Nat) : Raw.fs (shell j (pile (j+2) 1)) 1 =
    some (shell j (.snoc .nil (two (j+3) 1))) := by
  let t := j+3
  let H := Expr.snoc .nil (two t t)
  let C := (bare 2).snoc 1 H
  let B := (pile 1 j).snoc C
  let f : Focus := ⟨t,t+1,bare t,1,false⟩
  have loc : locate t H = some ⟨t,t+1,bare t,0,false⟩ := by
    simp [H,locate,t,two,bare,Expr.columns]
  have l : locate 2 B = some f := by
    rw [show B = (pile 1 j).snoc ((bare 2).snoc 1 H) from rfl, locate, addr,loc]; rfl
  change run 0 (one.snoc (.snoc .nil 1 B)) 1 = _
  rw [run,show 0+one.columns.length+1 = 2 from rfl,l]
  have ht : 2 < t := by unfold t; omega
  simp only [f, Bool.false_eq_true,false_and,if_false,false_or,if_pos ht]
  have s : run 2 B 1 = some ((pile 1 j).snoc ((bare 2).snoc 1 (.snoc .nil (two t 1)))) := by
    rw [show B = (pile 1 j).snoc ((bare 2).snoc 1 H) from rfl,run,addr,loc]
    simp only [show j+3=t from rfl, Bool.false_eq_true, false_and,if_false,false_or,lt_irrefl]
    change splice 2 B f 1 = _
    have donor : B.columns[t-2-1]? = some C := by
      rw [show t-2-1 = (pile 1 j).columns.length by simp [t]]
      exact List.getElem?_concat_length
    have len : B.columns.length = j+1 := by simp [B,Expr.columns]
    have after : B.columns.drop (t-2) = [] := List.drop_eq_nil_of_le (by omega)
    unfold splice
    simp only [f, if_neg (by omega : ¬ (t ≤ 2 ∨ 2 + B.columns.length < t ∨ t+1 ≤ t)),
      donor,after,Option.getD_some]
    have ret : retain t (t+1-t) C.entries (bare t).entries = [(1,H)] := by
      change retain t (t+1-t) [(2,.nil),(1,H)] [(t,.nil)] = _
      rw [retain]; change retain t (t+1-t) [(1,H)] [] = _; rw [retain]
    rw [ret, if_neg (by simp)]
    change some (replace 0 0 (loop f .nil [(1,H)] 0 1) 1 B) = _
    rw [loop,loop]
    have fresh : prepend f .nil [(1,H)] 0 [] = [two t 1] := by
      simp only [prepend,f,if_true,Nat.zero_mul,← LetterBridge.entries_raise,fixedCol]
      rfl
    rw [fresh]
    simp only [B,C,replace,fixed0,fixedCol, bump,add_zero,ite_self,H]; rfl
  rw [s]; rfl

/-- Above this inner context, both enclosing addresses exceed 1. -/
theorem inner_zero (j : Nat)
    (g : Generated (shell j (.snoc .nil (two (j+3) 1)))) :
    Steps (shell j (.snoc .nil (bare (j+3)))) (shell j (.snoc .nil (two (j+3) 1))) := by
  let C := (Ctx.root.push one .nil 1).push (pile 1 j) (bare 2) 1
  have free : C.Free 1 := ⟨by omega,by decide,trivial⟩
  exact C.erase (c := bare (j+3)) (b := .nil) (by simp [bare]) g (.inl free)
    (fun _ l _ _ _ => .inl (free.mono l.le))

def frame : Frame := ⟨one,.nil,1⟩

/-- After duplicating the `1`, keep `(2,1)`. The only following column
has just one head, allowing a whole-height cut to its bare parent. -/
theorem sentinel_zero (j : Nat) :
    Raw.fs (frame.put (ctrl 1 j (two 2 1) 0)) 1 =
      some (frame.put ((fin j).snoc (row (j+3) (raise 1 (j+2) (pile 1 j))))) := by
  let s := two 2 1
  let h := ctrl 1 j s 0
  let after := Expr.snoc .nil (row 1 h)
  have ret : retain 1 (R4Lower.addr 1 j-1) [] s.entries = [] := by rw [retain]
  have fs := R4Lower.fs_loop (f:=frame) (u:=1) (j:=j) (z:=0) (c:=.nil) (s:=s)
    rfl (R4Lower.Shell.pair 1 0) (by decide) rfl ret (a:=after) rfl (.inl (by simp [after])) 1
  rw [fs,loop,loop]
  have fr : prepend (R4Lower.mark 1 j s 0) after [] 0 [] =
      [s,row (j+3) (raise 1 (j+2) (pile 1 j))] := by
    simp only [prepend, R4Lower.mark, after, reduceCtorEq, if_false,
      show R4Lower.addr 1 j-1 = j+2 by unfold R4Lower.addr; omega,
      Nat.zero_mul,Nat.zero_add,Nat.one_mul,List.map_nil,List.append_nil,
      ← LetterBridge.entries_raise, fixedCol, listed,row,h,ctrl,replace,Trim.recover,
      bump,if_neg (lt_irrefl 1),show 1+(j+2)=j+3 by omega]
    rfl
  rw [Column.entries,fr,Expr.ofColumns,List.foldl_append,
    show (pile 1 j).columns.foldl Expr.snoc .nil = _ from Trim.recover (pile 1 j)]
  rfl

/-- Lower the last `2` into a `1` whose own height has been shortened
just enough to fire the multiplicity-two inner special. -/
theorem to_sentinel (j : Nat) (hj : 0 < j) :
    Steps (frame.put (ctrl 1 j (two 2 1) 0)) (Fn j) := by
  have step : Raw.Step (shell j (pile (j+2) j)) (Fn j) :=
    ⟨by simp [Fn,wrap],1,LetterHeight.from_star j⟩
  have trim : Steps (shell j (pile (j+2) 1)) (shell j (pile (j+2) j)) := by
    have cut := LetterHeight.cut_tail (j+2) 1 (j-1)
    rw [show 1+(j-1)=j by omega] at cut
    apply walk_path (ns:=List.replicate (j-1) 0)
    apply Trim.Cut.walk
    apply Trim.Cut.inside one .nil 1
    apply Trim.Cut.inside (pile 1 j) (bare 2) 1
    rw [show 0+one.columns.length+1=2 from rfl,addr]; exact cut
  have p := (trim.tail step).head (show Raw.Step (shell j (.snoc .nil (two (j+3) 1))) _ from
    ⟨by simp [shell,wrap],1,inner_drop j⟩)
  have q := (inner_zero _ (generated (generatedFn j) p)).trans p
  have dup := R4Lower.sentinel (f:=frame) (u:=1) rfl j 0
  rw [show R4Lower.addr 1 j = j+3 by unfold R4Lower.addr; omega] at dup
  exact q.head ⟨by simp [Frame.put],2,dup⟩

/-- The two-column seed admits the finite-label split at all positive dimensions.
No general clipping or existence hypothesis enters. -/
theorem first_split (j k : Nat) (hj : 0 < j) (hk : 0 < k) :
    Path (one.snoc (TBMS.Floor.refine .nil 1 (List.replicate k (fin j)))) (Fn j) := by
  have p := (to_sentinel j hj).head (show Raw.Step
    (frame.put ((fin j).snoc (row (j+3) (raise 1 (j+2) (pile 1 j))))) _ from
      ⟨by simp [Frame.put],1,sentinel_zero j⟩)
  let C := (Ctx.root.push one .nil 1).push (fin j) .nil (j+3)
  have barePath : Steps (frame.put ((fin j).snoc (bare (j+3)))) (Fn j) := by
    exact (C.columns (y:=.nil) (x:=raise 1 (j+2) (pile 1 j))
      (generated (generatedFn j) p) List.nil_prefix).trans p
  have same := R4Lower.same_one (f:=frame) (u:=1) rfl (R4Lower.Shell.pair 1 0) j
  rw [show R4Lower.addr 1 j = j+3 by unfold R4Lower.addr; omega] at same
  have q : Steps (outer .nil ((fin j).snoc (two 2 1))) (Fn j) :=
    barePath.head ⟨by simp [Frame.put],1,same⟩
  have clip : Steps (outer .nil ((fin j).snoc (bare 2))) (Fn j) := by
    apply Relation.ReflTransGen.trans _ q
    exact inner_erase (b:=one) (P:=.nil) (p:=1) (h:=fin j) (c:=bare 2) (r:=1)
      (generated (generatedFn j) q) (by simp [bare]) (by simp [R4Prefix.Naked,bare,Column.entries])
      (by decide)
  exact .head' ⟨active _ _,_,LetterHeight.special one .nil 0 (fin j) k hk⟩ clip

#print axioms inner_drop
#print axioms inner_zero
#print axioms sentinel_zero
#print axioms to_sentinel
#print axioms first_split
end WeakE.Cover.Write.Seed
