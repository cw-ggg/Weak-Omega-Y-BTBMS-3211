import R5ZChainLeafSplit

/-! 零地址双头附高在任意壳后的原生递推。物理父号均以一为起点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZChain.HZY.Height
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5WReselectReview (Cut)
open R5PointAnchor (code child Live bare)
open R5Series (Exit)
open R5TriProbe (R)
noncomputable section
variable {x y z : Cut} {b : Expr} {c : Column} {r i d : ℕ} {cs : List Column}

def key (d : ℕ) : Expr := .snoc .nil ((bare d).snoc 1 .nil)
def zero (b : Expr) (c : Column) (r : ℕ) := b.snoc (c.snoc r (key (b.columns.length+1)))
def focus (d : ℕ) : Focus := ⟨1,d+1,bare d,1,false⟩
def body (cs : List Column) (d : ℕ) (c : Column) (r : ℕ) :=
  (Expr.ofColumns cs).snoc (c.snoc r (key d))
def tape (cs : List Column) (d : ℕ) (c : Column) (r j n : ℕ) :=
  loop (focus d) (body cs d c r) [] j n

theorem initial (e : b.columns = .nil :: cs) (c : Column) (r n : ℕ) :
    Raw.fs (zero b c r) n = some (b.snoc (c.snoc r
      (Expr.ofColumns (tape cs (b.columns.length+1) c r 0 n)))) := by
  let d := b.columns.length+1
  have p : 0 < d := by unfold d;omega
  have src : Expr.ofColumns ((zero b c r).columns.drop 1) = body cs d c r := by
    apply cols_inj; simp [TBMSY.Band.list_columns,Expr.columns,zero,e,body,d]
  have empty : ((zero b c r).columns[0]?).getD .nil = .nil := by simp [zero,Expr.columns,e]
  have ok : ¬(1 ≤ 0 ∨ 0+(zero b c r).columns.length < 1 ∨ d+1 ≤ 1) := by
    simp [zero,Expr.columns,e,d]
  have u : Raw.fs (zero b c r) n = splice 0 (zero b c r) (focus d) n := by
    rw [zero,Raw.fs,run,Nat.zero_add,key,locate,locate]
    simp [bare,focus,d,above,Expr.columns]
  rw [u]
  simp only [splice,focus,ok,ite_false,Nat.sub_zero,Nat.sub_self,empty,src,Nat.add_sub_cancel,
    Column.entries,retain]
  rw [if_neg (by simp [body]),zero]
  simp [bump,key,replace,fixed0,fixedCol,Expr.columns,tape,focus,d]

theorem block (h : 0 < d) (cs : List Column) (c : Column) (r j n : ℕ) :
    tape cs d c r j (n+1) = bare ((j+1)*d) :: (cs.map (raiseColumn 1 ((j+1)*d)) ++
      [(raiseColumn 1 ((j+1)*d) c).snoc (bump 1 ((j+1)*d) r)
       (Expr.ofColumns (tape cs d c r (j+1) n))]) := by
  rw [tape,loop]
  simp [prepend,focus,body,replace,Expr.columns,listed,key,raised_columns,TBMSY.Band.list_columns,
    ← raised_entries,tape,bare,bump,show ¬ d < 1 by omega,raiseColumn,raise,Nat.succ_mul,add_comm]

theorem next_tape (h : 0 < d) (cs : List Column) (c : Column) (r j n : ℕ) :
    (tape cs d c r j n).map (raiseColumn 1 d) = tape cs d c r (j+1) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have q : raise 1 d (Expr.ofColumns (tape cs d c r (j+1) n)) =
        Expr.ofColumns (tape cs d c r (j+1+1) n) := by
      apply cols_inj;rw [raised_columns,TBMSY.Band.list_columns,TBMSY.Band.list_columns,ih]
    have p : 0 < (j+1)*d := Nat.mul_pos (Nat.succ_pos _) h
    have k (a : ℕ) : bump 1 d (bump 1 ((j+1)*d) a) = bump 1 ((j+1+1)*d) a := by
      rw [Nat.succ_mul (j+1) d];unfold bump;split_ifs <;> omega
    rw [block h,block h,List.map_cons,List.map_append,List.map_cons,List.map_nil,raiseColumn,q,k,
      R5PointAnchor.shift_cols,List.map_map]
    simp only [Function.comp_def,R5PointAnchor.shift_cols,Nat.succ_mul,bare,raiseColumn,raise]
    simp [bump]

theorem code_at (e : b.columns = .nil :: cs) (z : code x = zero b c r) (n : ℕ) :
    code (child x n) = b.snoc (c.snoc r (Expr.ofColumns (tape cs (b.columns.length+1) c r 0 n))) := by
  apply R5PointAnchor.next_code;rw [z,initial e]

theorem installed (e : (code x).columns = .nil :: cs) (ne : Column.nil ∉ cs) (d : ℕ) :
    (J d x).columns = bare d :: cs.map (raiseColumn 1 d) := by
  rw [J,Exit.cols,e,List.map_cons]
  refine congrArg (List.cons (bare d)) (List.map_congr_left ?_)
  intro a m
  have g := Exit.ok_good (generated_ok (R5PointAnchor.gen x)) a (by rw [e];exact List.mem_cons_of_mem _ m)
  have f : (Exit.mk d).column a = (Exit.mk d).cells a := by
    have no : a ≠ .nil := fun k => ne (k ▸ m)
    cases a <;> first | contradiction | rfl
  rw [f];apply column_eq;rw [Exit.ents,raised_entries]
  refine List.map_congr_left fun u w => ?_
  have pos : 0 < u.1 := by
    obtain ⟨p,H⟩ := u
    have o := generated_ok (R5PointAnchor.gen x)
    have aux {B : Stack} {k i : ℕ} {t : Expr} (q : OK B k i t) (v : a ∈ t.columns) : 0 < p := by
      induction q with
      | nil => simp [Expr.columns] at v
      | snoc _ _ b _ ih _ =>
        rw [Expr.columns,List.mem_append,List.mem_singleton] at v
        rcases v with v|rfl
        · exact ih v
        exact (b (p,H) w).1
    exact aux o (by rw [e];exact List.mem_cons_of_mem _ m)
  have k := g u w
  obtain ⟨_,_,_,o,l⟩ := k
  rw [Exit.cell,Exit.inside _ (g u w),R5PointAnchor.Move.inside _ o l,raised, bump,if_neg (by omega)];rfl

theorem recurse (e : b.columns = .nil :: cs) (ne : Column.nil ∉ cs)
    (z : code x = zero b c r) (n : ℕ) : code (child x (n+1)) = put b c r (child x n) := by
  let d := b.columns.length+1
  have k := code_at e z n
  have f : (code (child x n)).columns = .nil :: (cs ++
      [c.snoc r (Expr.ofColumns (tape cs d c r 0 n))]) := by
    rw [k,Expr.columns];unfold d;rw [e];rfl
  have q := installed f (by simp [ne]) d
  rw [code_at e z,put]
  apply congrArg (Expr.snoc _);apply congrArg (Column.snoc _ _)
  apply cols_inj;rw [TBMSY.Band.list_columns,q,List.map_append,List.map_cons,List.map_nil,raiseColumn]
  have u : raise 1 d (Expr.ofColumns (tape cs d c r 0 n)) = Expr.ofColumns (tape cs d c r 1 n) := by
    apply cols_inj;rw [raised_columns,TBMSY.Band.list_columns,TBMSY.Band.list_columns,
      next_tape (show 0 < d from Nat.succ_pos _)]
  rw [u,block (Nat.succ_pos _),zero_add,one_mul]

theorem reset (e : b.columns = .nil :: cs) (ne : Column.nil ∉ cs)
    (z : code x = zero b c r) (l : R y < R (child x 0)) (n : ℕ) :
    ∃ t : Cut, code t = copies b c r y n ∧ R t < R x := by
  obtain ⟨t,u,v⟩ := supply (recurse e ne z 0) l n
  exact ⟨t,u,v.trans (R5PointAnchor.smaller (by simp [z,zero]) _)⟩
end
end R5ZChain.HZY.Height
