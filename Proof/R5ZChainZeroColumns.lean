import R5ZChainZeroCopy

/-! 普通点的单裸头列群，零基父号为前面那列双头的地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5Series R5Series.Grid
open R5WReselectReview (Cut)
open R5PointAnchor (code child duo bare)
noncomputable section
variable {u h i n : ℕ} {cs ds : List Column} {x y : Cut}

def tail (cs : List Column) (h : ℕ) := cs ++ duo :: List.replicate h (bare (cs.length+1))

theorem size (cs : List Column) (h : ℕ) : (tail cs h).length = cs.length+1+h := by
  simp [tail];omega

theorem snoc (cs : List Column) (h : ℕ) : tail cs (h+1) = tail cs h ++ [bare (cs.length+1)] := by
  rw [tail,tail,List.replicate_succ',List.append_assoc,List.cons_append]

theorem repeatB (e : (code y).columns = tail cs (h+1)) (l : 0 < cs.length) :
    repeatable (tail cs h) cs.length (dbl 0 0) y := by
  rw [snoc] at e
  refine bare_repetition e ?_ l l
  rw [tail,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem active (e : (code y).columns = tail cs (h+1)) : R5PointAnchor.Live (code y) := by
  refine ⟨.ofColumns (tail cs h),.nil,cs.length+1,.nil,?_⟩
  apply Scope.cols_inj;rw [e,snoc,Expr.columns,TBMSY.Band.list_columns];rfl

theorem raised (d : ℕ) (l : u ≤ i) : raiseColumn (u+1) d (bare (i+1)) = bare (i+d+1) := by
  unfold bare;rw [raiseColumn,Socket.bump_succ,TBMSY.BTBMS.NER.bump,if_neg l.not_gt];rfl

theorem slide (l : 0 < u) (p : u < cs.length) (d : ℕ) (q : ds.length = u+1+d) :
    Grid.splice ds (tail cs h) u d = tail (Grid.splice ds cs u d) h := by
  rw [tail,Grid.splice,Grid.splice,tail,List.drop_append_of_le_length p,List.map_append,List.map_cons,
    List.map_replicate,raised d p.le,List.append_assoc]
  change _ ++ (_ ++ raiseColumn _ _ (dbl 0 0) :: _) = _
  rw [new_dbl,TBMSY.BTBMS.NER.bump,if_pos l]
  rw [List.length_append,List.length_map,List.length_drop,q,show u+1+d+(cs.length-(u+1)) = cs.length+d by omega]
  rfl

theorem ordinary (e : (code y).columns = tail cs (h+1)) (l : 0 < cs.length) (n : ℕ) :
    (code (child y (n+1))).columns = tail (code (child y n)).columns h ∧
    (code (child y n)).columns.length = cs.length+(n+1)*(h+1) := by
  have r := repeatB e l
  induction n with
  | zero =>
    have d : (tail cs h).drop (cs.length+1) = List.replicate h (bare (cs.length+1)) := by
      rw [tail,List.drop_append,List.drop_eq_nil_of_le (by omega : cs.length ≤ cs.length+1),Nat.add_sub_cancel_left];rfl
    rw [r.2 0,r.1,Grid.splice,d,List.map_replicate,raised _ le_rfl,size]
    conv => lhs;rhs;rw [tail,size]
    rw [
      List.append_assoc,show cs.length+(cs.length+1+h-cs.length) = cs.length+1+h by omega,zero_add,one_mul]
    exact ⟨rfl,by omega⟩
  | succ n ih =>
    obtain ⟨m,k⟩ := ih
    have p : cs.length < (code (child y n)).columns.length := by rw [k,Nat.succ_mul];omega
    constructor
    · rw [r.2 (n+1),m,slide l p _ (by rw [List.length_append,size];simp;omega),← r.2 n,m]
    rw [m,size,k,Nat.succ_mul (n+1)];omega
end
end R5ZChain.HZY.Zero
