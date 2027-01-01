import R5ZRaisedBTJoint
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5ZTreeBT hiding origin
open R5WReselectReview (Cut)
variable {r i p : ℕ} {E d e : Forest} {c o : ColAddr} {x y : Cut}

theorem sender (std : IsStd E) (s : Stripe E r) (z : c.resolve 0 r = some (R5ZFan.outer r))
    (a : E.colAt c = some (pair p)) : ∃ i o q, c.resolve 0 i = some o ∧ r ≤ i ∧
    E.colAt o = some (pair q) ∧ R5Z.Phys.body E c < shift i (c.num 0-i) (R5Z.Phys.body E o) := by
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [a];rfl)
  have v : parents E c = [p,0] := by rw [parents,a];rfl
  obtain ⟨j,t,l⟩ := s.high (std_inL std) m z
  rw [v] at t;obtain rfl := Option.some.inj (show some p = some j from t)
  have k : (parents E c)[1]? = some 0 := by rw [v];rfl
  have g := (std_inL std).2.2.2.1 _ m _ _ k
  have path := to_along g rfl
  have q : query E c 1 = unitQ := by rw [query,R5Z.Phys.row,R5Z.Phys.raw,a];rfl
  have b : cutStart E c 1 = p := by rw [cutStart,if_neg (by decide),v];rfl
  rw [b] at path
  have ne : query E c 1 ≠ [] := by rw [q];simp [unitQ]
  obtain ⟨_,_,i,o,u,f,j,h,w,_⟩ := returns_old (std_inL std)
    (fun _ _ t e => s.earlier std m z t e) ne l path s.1
  rw [← b] at h
  have up : IsUpward E c 1 i := isUpward_iff_parents_D7.mpr
    ⟨m,by rw [v];simp,fun _ t => (Option.some.inj (t.symm.trans k)).trans_lt (s.1.trans_le j)⟩
  refine ⟨i,o,u,f,j,w,native_body std ne up (g_subpath (std_inL std) ne h) f ?_⟩
  rw [q,rest,R5Z.Phys.row,R5Z.Phys.row,R5Z.Phys.raw,a,R5Z.Phys.raw,w]
  change [(0,Tree.empty)] = ([(u,Tree.empty),(0,Tree.empty)] : Row Key).drop
    (cursor [Tree.empty,Tree.empty] unitQ)
  simp [cursor,unitQ,cursor_nil_right]

theorem climb (std : IsStd E) (s : Stripe E r) (z : c.resolve 0 r = some (R5ZFan.outer r))
    (a : E.colAt c = some (pair p)) : R5Z.Phys.body E c <
    shift r (c.num 0-r) (R5Z.Phys.body E (R5ZFan.outer r)) := by
  induction c using (measure (fun c : ColAddr => c.num 0)).wf.induction generalizing p with
  | h c ih =>
    obtain ⟨i,o,q,f,j,w,b⟩ := sender std s z a
    rcases j.eq_or_lt with rfl|l
    · obtain rfl := Option.some.inj (f.symm.trans z);exact b
    have g := ColAddr.resolve_lt f
    have t := ColAddr.resolve_num f
    have m := ih o (t.trans_lt g) ((ColAddr.resolve_of_resolve_lt f l).trans z) w
    rw [t] at m
    apply b.trans
    have h := (shift_lt_shift i (c.num 0-i)).mpr m
    rw [gap_comp _ l.le le_rfl,Nat.add_sub_of_le g.le] at h
    exact h

end R5ZRaisedBT
