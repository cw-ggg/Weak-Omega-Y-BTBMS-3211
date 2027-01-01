import R5ZRaiseImageBTMaterial
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll moved movedCol value_eq)
open R5ZRaisedBT hiding outer
open R5ZTreeBT (packet)
variable {s t : Forward} {f : ℕ → ℕ} {p n r i : ℕ}
  {c : Column} {cs ds bs : List Column} {v d : Forest} {l : Layer} {b : Book} {w : List Forest}
open R5WEqualityWindow (term forest earlier)
open R5ZRenameBT (Bounded)

theorem Candidate.primary_bound (v : Candidate b w d) (u : Input b w) :
    ∃ x : R5WReselectReview.Cut, primary d ≤ x.val.val := by
  obtain ⟨a,s,_⟩ := u.valid.decode
  obtain ⟨x,t⟩ := R5ZPaste.check_iff.mp a
  rw [t] at s
  let n := mu x.val.val+1
  refine ⟨⟨term n,earlier n⟩,?_⟩
  change primary d ≤ (term n).val
  rw [R5ZRenameBT.guard_le v.block]
  have e : lift (limitAt n) = R5ZRenameBT.guard n := by
    let H := Tree.node (List.replicate (n+1) (twice 1))
    change Tree.node (doubleRoot :: (capBT (.node ([] ++ [[(0,H)]]))).cols) = _
    rw [cap_snoc,show [(0,H)] = [] ++ [(0,H)] from rfl,cap_col,tip,if_neg (by simp [Keep])]
    unfold H;rw [cap_ladder];rfl
  have g := limit_align (R:=Charged b) n;rw [e] at g
  have j := (compare_all (price_order u.legal.order) v.aligned start_link g).lt
  have h : x.val.val < limitAt n := R5ZRaisedBT.bound le_rfl
  conv_lhs at h => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
  rw [limitAt,board_lt] at h
  rw [t] at j
  have y : DoubleBlock (R5ZRenameBT.guard n) := by
    rw [← e];have z : Strong (show R5WReselectReview.Cut from ⟨term n,earlier n⟩).val.val := by change Strong (term n).val;rw [forest];exact limit_clean _
    have y := lift_block ((strong_raw _).mp z).1;change DoubleBlock (lift (term n).val) at y;rw [forest] at y;exact y
  exact le_of_lt ((R5ZTreeBT.tails_lt v.block y).mpr
    (j.mpr ((List.cons_lt_cons_iff.mp h).resolve_left (lt_irrefl _)).2))

theorem Candidate.bounded (v : Candidate b w d) (u : Input b w) (a : R5ZRenameBT.Local d) : Bounded d := by
  obtain ⟨x,e,s⟩ := R5ZBTAdmit.root_exists
  rcases best_cases d with z|⟨m,t,k,y⟩
  · exact ⟨x,z.trans_le e.ge⟩
  rcases R5ZRenameBT.strong_bound v.block s a e t k with ⟨p,r⟩|h
  · exact ordinary_bound (stk:=[]) (n:=mu d+1) (m:=m) v.ordinary rfl
      (by rw [R5ZPaste.node_cols];exact t) k y r
  obtain ⟨z,j⟩ := v.primary_bound u
  exact ⟨z,(y.trans_le h).trans j⟩

theorem Candidate.real_iff (v : Candidate b w d) (u : Input b w) :
    RealHead d ↔ R5ZRenameBT.Local d := by
  refine ⟨fun a => ⟨R5ZRenameBT.start_legal a.1,R5ZRenameBT.interior a.1⟩,fun a => ?_⟩
  exact ⟨R5ZRenameBT.from_bound v.block a (v.bounded u a),v.bare_free,v.pair_free⟩
end R5ZRaiseImageBT
