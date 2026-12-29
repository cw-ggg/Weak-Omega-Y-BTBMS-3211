import R5PointWeakRoot
import R5PointWeakDouble

/-! 以无父端为共同数值父的尾段。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame
set_option maxHeartbeats 1200000

variable {F : Frame} {u v p z : F.Node}

theorem tuniq (a : F.upper u = none) (b : F.upper v = none) (c : u.1 = v.1) : u = v := by
  have l : ¬u.2.val+1<F.length u.1 := fun s => by simp [upper,s] at a
  have r : ¬v.2.val+1<F.length v.1 := fun s => by simp [upper,s] at b
  have i := u.2.isLt
  have j := v.2.isLt
  have g := congrArg F.length c
  apply Executable.ref_injective
  exact congrArg₂ Canonical.Ref.mk (congrArg Fin.val c) (by omega)

/-- 从已知父端的节点走到本列最高点。每上升一个节点，次数增一，值减一。 -/
theorem terminal_cost {u : F.Node} (n : F.Normal) (p0 : F.upper p = none) (a : F.P u = some p)
    (c : z.1 = u.1) (t : F.upper z = none) :
    F.value u + Row.jump (F.height u) (F.height p) = 1 + Row.jump (F.height z) (F.height p) := by
  induction m : F.value u using Nat.strong_induction_on generalizing u with
  | h m ih =>
    have pos := P_value n.toOrdered a
    have ru := real_of_value_pos n.toOrdered (pos.1.trans pos.2)
    have rp := real_of_value_pos n.toOrdered pos.1
    have one := n.value_one_of_upper_none rp p0
    obtain ⟨w,h⟩ := n.upper_of_parent a
    obtain ⟨q,r,b,e,_⟩ := n.upper_step _ _ ru h
    obtain rfl := Option.some.inj (r.symm.trans a)
    have j : Row.jump (F.height w) (F.height q) = Row.jump (F.height u) (F.height q)+1 := by
      rw [b,Row.B,Row.bump_eq_of_jump_le (le_refl _),Row.jump_comm,Row.jump_bump]
    have rw' : Real w := by change 0 < w.2.val;rw [(upper_spec h).2];omega
    have col := c.trans (upper_spec h).1.symm
    cases top : F.upper w with
    | none =>
      have wt := tuniq t top col
      have const := n.value_one_of_upper_none rw' top
      rw [wt];omega
    | some v =>
      have key := (candidate_after_upper n a h).resolve_right (by rintro ⟨y,yh,_⟩;rw [p0] at yh;contradiction)
      have ww := n.upper_nontrivial _ _ rw' top
      have ne : F.P w = some q := (P_iff n.toOrdered).mpr ⟨q,key,.here pos.1 (by omega)⟩
      have recu := ih (F.value w) (by omega) ne col rfl
      omega

variable {K : ℕ}

theorem bottom_cost (n : F.Normal) (r : Real p) (a : Double.Ladder F p)
    (ed : Public.Edge F K p.1.val) (c : u.1.val = p.1.val+1) (h : F.height u = F.height p)
    (col : z.1 = u.1) (top : F.upper z = none)
    (price : ∀ w : F.Node, w.1 = p.1 → F.upper w = none → Row.jump (F.height z) (F.height w) = K+1) :
    F.value u + 2 = K+2+2*F.value p := by
  induction a generalizing u
  all_goals
    have e := Double.adjacent n r ed c h
    have g := P_value n.toOrdered e
    have ru := real_of_value_pos n.toOrdered (g.1.trans g.2)
  case top v t =>
    have q := terminal_cost n t e col top
    rw [price v rfl t,h,Row.jump_self] at q
    have ov := n.value_one_of_upper_none r t
    omega
  case step v w l d val _ ih =>
    obtain ⟨x,b⟩ := n.upper_of_parent e
    obtain ⟨y,f,row,sum,_⟩ := n.upper_step _ _ ru b
    obtain rfl := Option.some.inj (f.symm.trans e)
    rw [h,Row.B,Row.jump_self,← d] at row
    have cw := (upper_spec l).1
    have cx := (upper_spec b).1
    have realw : Real w := by change 0 < w.2.val;rw [(upper_spec l).2];omega
    have q := ih (u:=x) realw (by rw [cw];exact ed) (by rw [cw,cx,c]) row (col.trans cx.symm)
      (fun w' co => price w' (co.trans cw))
    omega

end R5PointWeak.Seam
