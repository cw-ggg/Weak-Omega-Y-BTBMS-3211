import R5ZRaiseGridYGrip
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5ZRenameYFull (Grip part slice_iff)
variable {s t a b : Expr} {i j d k : ℕ} {x y z u v w : Word}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1
open R5ZRenameYFull (grip_at part_eq owner_test link_one split_part split_pre)
variable {g : Zones} {pre r : Word} {m n : ℕ}

theorem project_legal (q : Projection s t) (p : Twin t) (a : Strong s) (h : Legal false pre g)
    (e : s.val = pre ++ render g) (b : pre = fullHead r) (c : 4 ∈ r) (f : Above 4 (render g)) :
    ∃ u, Legal false (t.val.take (pre.length+1)) u ∧ render u = t.val.drop (pre.length+1) ∧
      values u = values g := by
  have st := p.input.strong
  have size := q.1
  induction h generalizing r with
  | nil pre =>
    have l : pre.length+1 = len t := by rw [←size,len,e];simp [render]
    exact ⟨[],.nil _,by rw [l,len,List.drop_length];rfl,rfl⟩
  | @keep pre g x m o k _ ih =>
    have l : 2 ≤ pre.length := by simp [b,fullHead]
    have z : pre.length+1 < len t := by rw [←size,len,e,render_keep];simp
    obtain ⟨y,d,v,j⟩ := owner_test st.toThin (link_one st) (by omega) z
    have no : ¬ Low (code s) pre.length := by
      subst pre;exact skipped (R5ZRenameY.full_owner c (f _ List.mem_cons_self) o) (z:=[1,2]) e (by decide) (by change m+1 < x at k;omega)
    have w : y+1 < num t.val (pre.length+1) := by
      refine lt_of_le_of_ne v fun g => no ?_
      intro h i u
      have v := q.2.mp u;rw [push_right l] at v
      exact ((Failure.raised _ _ _).trans_eq (j.mpr g.symm v)).antisymm (minG u)
    obtain ⟨u,h,r',m'⟩ := ih (by rw [e,render_keep,List.append_assoc];rfl) (r:=r ++ [x])
      (by rw [b];rfl) (List.mem_append_left _ c) (fun _ y => f _ (.tail _ y))
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem z,←val_num z] at h
    rw [List.length_append,List.length_singleton] at r'
    exact ⟨_,.keep d w h,by rw [render_keep,r',List.drop_eq_getElem_cons z,←val_num z],m'⟩
  | @hole pre g m ds v j o stop _ ih =>
    obtain rfl := j.plain rfl
    subst pre
    change owner (fullHead r) (m+1) = some m at o
    change Above 4 (lowOut m v ++ render g) at f
    rw [above_append] at f
    have nz : v ≠ [] := fun y => j.live rfl (by rw [y];rfl)
    have eq : s.val = fullHead r ++ lowOut m v ++ render g := by rw [List.append_assoc];exact e
    obtain ⟨k,h,w⟩ := grip_at (pre:=2::r) a.toThin o List.mem_cons_self
      (fun _ t => (by decide : 2 < 4).trans (f.1 _ t)) eq j.point nz stop
    have low : 2 ≤ k := by
      have y : 4 < m+1 := f.1 _ (by obtain ⟨_,eq⟩ := R5ZRenameY.start j.point nz m;rw [eq];simp)
      have := h.pos
      by_contra z;rw [show k=1 by omega,eq] at w;change 2=m at w;omega
    have y := q.grip p h low
    have d := q.piece p a.toThin h low (w:=v) (by rw [w];exact part_eq eq)
    obtain ⟨u,l,z,v'⟩ := ih eq (r:=r ++ lowOut m v) rfl (List.mem_append_left _ c) f.2
    obtain ⟨n,own,_,test⟩ := owner_test st.toThin (link_one st) (by simp) (y.end_lt.trans_le y.size)
    have t := test.mp (fun ⦃_ _⦄ a => (y.peak.high a).1.antisymm (minG a))
    obtain rfl := Nat.succ.inj (t.symm.trans y.first)
    rw [t] at own
    refine ⟨_,.hole (ds:=[]) (v:=v) ⟨by simp [Pieces],fun _ => rfl,j.point,
      fun _ => mt (empty_iff j.point _).mp nz⟩ own (by rw [z];exact y.stop) ?_,?_,congrArg (List.cons _) v'⟩
    · change Legal false (_ ++ lowOut _ _) _;unfold fullHead;rw [←d,split_pre y.end_lt.le];exact l
    unfold fullHead;rw [render_hole,z,split_part y.end_lt.le,d];rfl
end R5ZRaiseGridY
