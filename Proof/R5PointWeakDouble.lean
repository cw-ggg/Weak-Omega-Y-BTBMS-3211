import R5PointWeak

/-! 有限行的相邻零次差分边使整列逐层倍增。 -/
set_option autoImplicit false
namespace R5PointWeak.Double
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame
set_option maxHeartbeats 1500000

inductive Ladder (F : Frame) : F.Node → Prop where
  | top {p : F.Node} : F.upper p = none → Ladder F p
  | step {p q : F.Node} : F.upper p = some q → F.height q = Row.bump (F.height p) 0 →
      F.value p = 2*F.value q → Ladder F q → Ladder F p

variable {F : Frame} {p u : F.Node}

def Low (F : Frame) (y : Fin F.width) := ∀ v : F.Node, v.1 = y → F.height v < Row.bump 1 1

private theorem ends (n : F.Normal) (e : F.P u = some p) (h : F.height u = F.height p)
    (t : F.upper p = none) (lo : Low F u.1) {v : F.Node} (a : F.upper u = some v) :
    F.upper v = none := by
  have pos := P_value n.toOrdered e
  have ru := real_of_value_pos n.toOrdered (pos.1.trans pos.2)
  have rp := real_of_value_pos n.toOrdered pos.1
  have rv : Real v := show 0 < v.2.val by rw [(upper_spec a).2];omega
  obtain ⟨b,f,hh,_,left⟩ := n.upper_step u v ru a
  obtain rfl := Option.some.inj (f.symm.trans e)
  rw [h,Row.B,Row.jump_self] at hh
  have key := Q_eq_left_of_barrier n.toOrdered left (hh ▸ (Row.lt_bump _ _).le)
    (fun z hz => by rw [t] at hz; contradiction)
  cases g : F.upper v with
  | none => rfl
  | some w =>
    have q : F.value b = 1 := n.value_one_of_upper_none rp t
    have s : F.P v = some b := (P_iff n.toOrdered).mpr
      ⟨b,key,.here pos.1 (q ▸ n.upper_nontrivial _ _ rv g)⟩
    have z := lo w ((upper_spec g).1.trans (upper_spec a).1)
    rw [← aboveHeight_of_upper g,n.above_row s,Row.B,Row.jump_comm,hh,Row.jump_bump] at z
    exact (not_lt_of_ge (Row.bump_monotone 1 (one_le_height n.toOrdered rv))
      (by rw [hh];exact z)).elim

theorem adjacent {K : ℕ} (n : F.Normal) (rp : Real p) (e : Public.Edge F K p.1.val)
    (c : u.1.val = p.1.val + 1) (h : F.height u = F.height p) : F.P u = some p := by
  have path := e.paths n rfl c (ready_bump n rp 0) (Nat.zero_le K)
  have leg : Leg F (Row.bump (F.height p) 0) p.1 u.1 := by
    cases path with
    | one t => exact t
    | step l r =>
      have a := l.lt n.toOrdered
      have b := r.lt n.toOrdered
      rw [Fin.lt_def] at a b
      omega
  obtain ⟨v,w,x,y,a,b⟩ := leg
  have hv := (parent_below n a b).2
  have good : Below F (Row.bump (F.height p) 0) p := by
    refine ⟨rp,Row.lt_bump _ _,?_⟩
    intro t g
    obtain ⟨_,_,z,_⟩ := n.upper_step _ _ rp g
    rw [z,Row.B];exact Row.bump_mono_exponent _ (Nat.zero_le _)
  have eq := hv.unique good n.toOrdered x.symm
  subst w
  have jump := (segment_of_parent n a b).jump_eq
  have same := node_eq_of_column_height n.toOrdered y ((Row.jump_eq_zero.mp jump).trans h.symm)
  subst v
  exact a

theorem double (n : F.Normal) (rp : Real p) (g : Ladder F p) (e : Public.Edge F 0 p.1.val)
    (c : u.1.val = p.1.val + 1) (h : F.height u = F.height p) (lo : Low F u.1) :
    Ladder F u ∧ F.value u = 2*F.value p := by
  induction g generalizing u
  all_goals
    have a := adjacent n rp e c h
    have s := P_value n.toOrdered a
    have ru := real_of_value_pos n.toOrdered (s.1.trans s.2)
    obtain ⟨v,b⟩ := n.upper_of_parent a
    have hv : F.height v = Row.bump (F.height u) 0 := by
      rw [← aboveHeight_of_upper b,n.above_row a,Row.B,h,Row.jump_self]
    obtain ⟨z,zp,sum,_,_⟩ := upper_values n ru b
    have zeq := Option.some.inj (zp.symm.trans a)
    subst z
  case top p t _ _ =>
    have k := ends n a h t lo b
    have vv := n.value_one_of_upper_none (node:=v)
      (show 0 < v.2.val by rw [(upper_spec b).2];omega) k
    have vp := n.value_one_of_upper_none rp t
    exact ⟨.step b hv (by omega) (.top k),by omega⟩
  case step p q pq ph pv _ ih _ _ =>
    have rq : Real q := show 0 < q.2.val by rw [(upper_spec pq).2];omega
    have eq : F.height v = F.height q := by rw [hv,h,ph]
    have col := (upper_spec b).1
    obtain ⟨l,eq'⟩ := ih (u:=v) rq (by rw [(upper_spec pq).1];exact e)
      (by rw [col,(upper_spec pq).1,c]) eq (by rw [col];exact lo)
    exact ⟨.step b hv (by omega) l,by omega⟩


/-- 自下而上每走一步，列值除二，行号增加一。 -/
theorem Ladder.length (n : F.Normal) (r : Real p) (l : Ladder F p) {i : ℕ}
    (v : F.value p = 2^i) : F.length p.1 = p.2.val + i + 1 := by
  induction l generalizing i with
  | @top p t =>
    have h := n.value_one_of_upper_none r t
    have last : ¬ p.2.val + 1 < F.length p.1 := by
      intro s
      simp [upper,s] at t
    cases i with
    | zero => have := p.2.isLt; omega
    | succ j => rw [pow_succ] at v;omega
  | @step p q a _ e _ ih =>
    obtain ⟨c,b⟩ := upper_spec a
    have s : Real q := by change 0 < q.2.val;rw [b];omega
    cases i with
    | zero => rw [pow_zero] at v;omega
    | succ j =>
      rw [pow_succ] at v
      have g := ih s (i:=j) (by omega)
      rw [b,c] at g
      omega

theorem Ladder.at_index (l : Ladder F p) {v : F.Node} (c : v.1 = p.1) (b : p.2.val ≤ v.2.val) :
    F.height v = (fun a => Row.bump a 0)^[v.2.val-p.2.val] (F.height p) := by
  induction l with
  | @top p t =>
    have last : ¬ p.2.val + 1 < F.length p.1 := by
      intro s
      simp [upper,s] at t
    have hi : v.2.val < F.length p.1 := v.2.isLt.trans_eq (congrArg F.length c)
    have e : v.2.val = p.2.val := by omega
    have eq : v = p := by apply Executable.ref_injective; exact congrArg₂ Canonical.Ref.mk (congrArg Fin.val c) e
    rw [eq,Nat.sub_self,Function.iterate_zero_apply]
  | @step p q a h _ _ ih =>
    rcases b.eq_or_lt with e | e
    · have eq : v = p := by
        apply Executable.ref_injective; exact congrArg₂ Canonical.Ref.mk (congrArg Fin.val c) e.symm
      rw [eq,Nat.sub_self,Function.iterate_zero_apply]
    obtain ⟨col,idx⟩ := upper_spec a
    rw [ih (c.trans col.symm) (by omega),h,show v.2.val-p.2.val = v.2.val-q.2.val + 1 by omega,
      Function.iterate_succ_apply]

end R5PointWeak.Double
