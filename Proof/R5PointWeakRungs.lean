import R5PointWeakLow

/-! 同列上下两父都落到同一目标列时，内部各父亦不越过。 -/
set_option autoImplicit false
namespace R5PointWeak.Seam
open OmegaY OmegaY.PTO OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.Expansion OmegaY.Canonical
set_option maxHeartbeats 1800000
variable {F : Frame} {a b u v : F.Node}

theorem parent_left (n : F.Normal) (a0 : F.P a = some b) (a1 : F.P u = some v)
    (c : a.1 = u.1) (h : F.height a ≤ F.height u) : v.1.val ≤ b.1.val := by
  induction m : F.value a using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    rcases h.eq_or_lt with e | lt
    · obtain rfl := node_eq_of_column_height n.toOrdered c e
      obtain rfl := Option.some.inj (a0.symm.trans a1)
      exact le_rfl
    obtain ⟨w,q⟩ := n.upper_of_parent a0
    obtain ⟨col,i⟩ := upper_spec q
    have j : a.2.val < u.2.val := by
      by_contra ne
      apply lt.not_ge
      cases a with
      | mk x k =>
        cases u with
        | mk y z =>
          change x = y at c;subst y
          exact (n.rows_strict x).monotone (le_of_not_gt ne)
    have le : F.height w ≤ F.height u := by
      have wc := col.trans c
      have ij : w.2.val ≤ u.2.val := by omega
      cases w with
      | mk x k =>
        cases u with
        | mk y z =>
          change x = y at wc;subst y
          exact (n.rows_strict x).monotone ij
    have rv := P_value n.toOrdered a0
    have rw' : Real w := by change 0 < w.2.val;omega
    have d := value_order n rw' (col.trans c) le
    have uv := P_value n.toOrdered a1
    obtain ⟨w',wp⟩ := n.parent_exists (u:=w) (by omega)
    obtain ⟨_,_,_,_,sm⟩ := upper_values n (real_of_value_pos n.toOrdered (rv.1.trans rv.2)) q
    exact (ih (F.value w) (by omega) wp (col.trans c) le rfl).trans
      (n.upper_parent_column_le a0 q wp)

theorem rungs (n : F.Normal) (a0 : F.P a = some b) (a1 : F.P u = some v)
    (c : a.1 = u.1) (d : b.1 = v.1) (equal : F.height a = F.height b) (eq : F.height u = F.height v)
    (t : F.upper v = none) (lo : Double.Low F a.1) (g : Double.Ladder F b) :
    Double.Ladder F a ∧ F.value a = 2*F.value b := by
  induction g generalizing a
  all_goals
    have s := P_value n.toOrdered a0
    have ra := real_of_value_pos n.toOrdered (s.1.trans s.2)
    have rb := real_of_value_pos n.toOrdered s.1
    obtain ⟨w,h⟩ := n.upper_of_parent a0
    obtain ⟨p,f,r,e,left⟩ := n.upper_step _ _ ra h
    obtain rfl := Option.some.inj (f.symm.trans a0)
    rw [Row.B,equal,Row.jump_self] at r
    have step : F.height w = Row.bump (F.height a) 0 := by rw [r,equal]
  case top tb =>
    have k := Double.ends n a0 equal tb lo h
    have one := n.value_one_of_upper_none (node:=w) (by change 0 < w.2.val;rw [(upper_spec h).2];omega) k
    have one' := n.value_one_of_upper_none rb tb
    exact ⟨.step h step (by omega) (.top k),by omega⟩
  case step q _ ih up heightQ val =>
    have same := r.trans heightQ.symm
    have wc := (upper_spec h).1
    have qc := (upper_spec up).1.trans d
    have rv := real_of_value_pos n.toOrdered (P_value n.toOrdered a1).1
    have hit : Below F (Row.bump (max (F.height q) (F.height v)) 0) v :=
      ⟨rv,(le_max_right _ _).trans_lt (Row.lt_bump _ _),fun z zt => by rw [t] at zt; contradiction⟩
    have le : F.height w ≤ F.height u := same.trans_le
      ((hit.maximal n.toOrdered qc ((le_max_left _ _).trans_lt (Row.lt_bump _ _))).trans_eq eq.symm)
    have rw' : Real w := by change 0 < w.2.val;rw [(upper_spec h).2];omega
    have d' := value_order n rw' (wc.trans c) le
    have uv := P_value n.toOrdered a1
    obtain ⟨w',wp⟩ := n.parent_exists (u:=w) (by omega)
    have e' := parent_left n wp a1 (wc.trans c) le
    have q' := Q_eq_upper_at_equal n.toOrdered left up same.symm
    obtain ⟨z,f',tr⟩ := (P_iff n.toOrdered).mp wp
    obtain rfl := Option.some.inj (q'.symm.trans f')
    have sameP : q = w' := by
      cases tr with
      | here => rfl
      | next _ qstep rest =>
        have bad := (rest.column_le n.toOrdered).trans_lt (Q_column_lt n.toOrdered qstep)
        rw [qc] at bad;omega
    obtain ⟨k,g⟩ := ih (wp.trans (congrArg some sameP.symm)) (wc.trans c) qc same (by rw [wc];exact lo)
    exact ⟨.step h step (by omega) k,by omega⟩

variable {K : ℕ} (p : Prep (K+2)) (l : 1 ≤ K)
include l

theorem even_cost {i n : ℕ} (lt : i < n) (y : Fin (ofMountain (M p n)).width)
    (hy : y.val = 2+i*2) : Double.Ladder _ (bottom (normal p n) y) ∧
    (ofMountain (M p n)).value (bottom (normal p n) y) = 2*2^i := by
  let F := ofMountain (M p n)
  let N := normal p n
  induction i generalizing y with
  | zero =>
    have a := Helpers.persists p ok lt
    rw [p.physicalBlock_zero] at a
    let x : Fin (ofMountain p.reduced).width := ⟨2,by change 2 < p.reduced.size;rw [p.reduced_size_eq];simp⟩
    let old := build_normal_of_success p.reduced_build
    have eq : a.mapNode (bottom old x) = bottom N y := node_eq_of_column_height N.toOrdered
      (Fin.ext ((a.mapNode_column _).trans hy.symm)) (by rw [a.mapNode_height,bottom_height,bottom_height])
    have val : F.value (bottom N y) = 2 := by
      rw [← eq];exact (congrArg Cell.value (a.mapNode_cell _)).trans (bottom_val p.reduced_build old x rfl)
    have r : Real (bottom N y) := Nat.zero_lt_one
    obtain ⟨w,hw⟩ := N.upper_exists (bottom N y) r (by change 1 < F.value _;omega)
    obtain ⟨q,e,b,sum,_⟩ := N.upper_step _ _ r hw
    have rv := P_value N.toOrdered e
    have r' : Real w := by change 0 < w.2.val;rw [(upper_spec hw).2];omega
    have high := N.real_positive w r'
    have price := P_height_le N.toOrdered e
    have he := one_le_height N.toOrdered (real_of_value_pos N.toOrdered rv.1)
    have same := price.antisymm ((bottom_height N y).trans_le he)
    have val' : (ofMountain (M p n)).value (bottom N y) = 2 := val
    refine ⟨.step hw ?_ (by omega) (.top ?_),val⟩
    · rw [b,same,Row.B_self]
    · cases t : F.upper w with
      | none => rfl
      | some z => have := N.upper_nontrivial _ _ r' t;omega
  | succ i ih =>
    obtain ⟨a,b,u,v,ca,cb,e,ha,hb,cu,cv,e',same,top⟩ := low_edges p l lt
    obtain ⟨s,cs,st,low⟩ := entrance p l lt
    obtain ⟨lad,val⟩ := ih (by omega) b.1 cb
    have eb : bottom N b.1 = b := node_eq_of_column_height N.toOrdered rfl
      ((bottom_height N _).trans hb.symm)
    have ea : bottom N y = a := node_eq_of_column_height N.toOrdered (Fin.ext (hy.trans ca.symm))
      ((bottom_height N _).trans ha.symm)
    have bound : Double.Low F a.1 := by
      intro w hw
      have pos : Real s := by
        by_contra bad
        have zd : s.2.val = 0 := Nat.eq_zero_of_not_pos bad
        have z : s.2.val+1 < (ofMountain (M p n)).length s.1 := by rw [zd];exact (bottom N s.1).2.isLt
        simp [upper,z] at st
      have hit : Below F (Row.bump (max (F.height w) (F.height s)) 0) s :=
        ⟨pos,(le_max_right _ _).trans_lt (Row.lt_bump _ _),fun z zt => by rw [st] at zt; contradiction⟩
      exact (hit.maximal N.toOrdered (hw.trans (Fin.ext (ca.trans cs.symm)))
        ((le_max_left _ _).trans_lt (Row.lt_bump _ _))).trans_lt low
    rw [eb] at lad val
    rw [ea]
    obtain ⟨g,w⟩ := rungs N e e' (Fin.ext (ca.trans cu.symm)) (Fin.ext (cb.trans cv.symm))
      (ha.trans hb.symm) same top bound lad
    exact ⟨g,by rw [w,val,pow_succ']⟩

end R5PointWeak.Seam
