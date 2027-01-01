import R5ZBTZonePieces

/-! 对一个完整挂接森林，严格支撑非空时必有某独立分量以支撑为前缀。 -/
set_option maxHeartbeats 1700000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5Series.Figure.Gate (fill)
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5TriProbe (R)
open R5PointAnchor (L mixed)
variable {x a y : Cut} {d F G : Forest}

theorem prefix_sandwich (c0 : Clean a) (l : a.val.val ≤ G) (u : G ≤ extra a.val.val) (p : F.cols <+: G.cols)
    (s : Strong F) : F.cols <+: a.val.val.cols := by
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  have k := le_of_not_gt (p.map tokens).le
  rw [← i G,extra,board_le] at u
  rcases List.prefix_or_prefix_of_prefix p (show a.val.val.cols <+: G.cols from by
      rw [← i a.val.val,← i G,board_le] at l
      rcases u.eq_or_lt with e|e
      · have z := (board_le _ _).mpr (le_of_eq e)
        have t := (board_le _ _).mpr (le_of_eq e.symm)
        rw [Tree.node.inj (z.antisymm t)];exact List.prefix_append _ _
      obtain ⟨cs,w,_⟩ := board_interval l e
      exact ⟨cs,w.symm⟩) with t|⟨cs,r⟩
  · exact t
  cases cs with
  | nil => rw [List.append_nil] at r;rw [r]
  | cons c cs =>
    have b : board F.cols ≤ board (a.val.val.cols ++ [lowRoot]) := k.trans u
    have h : tokens c ≤ tokens lowRoot := by
      by_contra! g
      apply b.not_gt;rw [← r];exact prepend_columns _ (List.Lex.rel g)
    have sm : tokens lowRoot < tokens doubleRoot := List.Lex.cons List.Lex.nil
    rcases shortest (h.trans sm.le) with rfl|rfl|rfl
    · have no := s.1.2
      rw [R4Validity.columns,← List.map_tail,← r,List.tail_append_of_ne_nil] at no
      · exact (no (List.mem_map.mpr ⟨[],by simp,rfl⟩)).elim
      · exact List.length_pos_iff.mp (width_pos (R5Global.Ordinary.positive c0))
    · exact (s.2 (by rw [← r];simp)).elim
    exact (h.not_gt sm).elim

theorem primary_lt (p : 0 < R x) : primary (mount x.val.val) < adjoin rootBT (mount x.val.val) := by
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  obtain ⟨cs,e⟩ := start p
  have j : embed 2 x.val.val = bare 1 :: (cs.map (Tree.mapCol (shiftVal 0 2))).map (fill 1) := by
    rw [embed,← i x.val.val,e,ker_shift_node];rfl
  let F := Tree.node (embed 2 x.val.val)
  have k : F = shift 0 1 (Tree.node (lowRoot :: (cs.map (Tree.mapCol (shiftVal 0 1))).map (fill 0))) := by
    unfold F;rw [j,ker_shift_node,List.map_cons,List.map_map,List.map_map,List.map_map]
    congr 3
    funext c
    cases c with
    | nil => rfl
    | cons =>
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,fill,
        if_neg (by simp [treeMapCol_eq_map]),fill,if_neg (by simp [treeMapCol_eq_map]),treeMapCol_map];rfl
  have r : primary (mount x.val.val) = rooted (removeBase 1 F) := rfl
  rw [r,k,remove_shift,rooted,Tree.cols,adjoin]
  obtain ⟨_,t⟩ := ((mount_double x.val.val).shifted (rootBT.cols.length-1)).start
  rw [t,board_lt]
  exact List.Lex.cons (List.Lex.rel (List.Lex.cons List.Lex.nil))

theorem supported_root {b z : Cut} (p : 0 < R x) (t : Admission b z (mount x.val.val)) :
    ∃ a : Cut, Clean a ∧ R a ≤ R x ∧ (support (mount x.val.val)).cols <+: a.val.val.cols := by
  let d := mount x.val.val
  have u : DoubleBlock d := mount_double _
  have h := support_min u t
  have small (z : best d < adjoin rootBT d) :
      ∃ a : Cut, Clean a ∧ R a ≤ R x ∧ (support d).cols <+: a.val.val.cols := by
    have l := h.2.2 rootBT (by decide) z
    have e : support d = rootBT := by
      refine l.antisymm ?_
      rw [support,floorAt,rootBT,board_le];exact List.cons_le_cons _ (nil_le_list _)
    obtain ⟨a,_,f⟩ := first p
    obtain ⟨cs,k,_⟩ := clean_cols f.clean
    exact ⟨a,f.clean,f.left,by rw [e,k];exact ⟨cs,rfl⟩⟩
  rcases best_cases d with z|⟨m,g,y,w⟩
  · apply small;rw [z,adjoin];obtain ⟨_,k⟩ := (u.shifted (rootBT.cols.length-1)).start
    rw [k,rootBT,board_lt];exact List.Lex.cons List.Lex.nil
  rcases peel (G:=.node (embed 2 x.val.val)) (c:=doubleRoot) g
      (by simp [doubleRoot,lowRoot]) with rfl|⟨m,k,rfl⟩
  · exact small (w.trans_lt (primary_lt p))
  obtain ⟨bs,cs,e,rfl⟩ := paid_root k (mount_protected _) y
  obtain ⟨a,c,j,t',l,f⟩ := at_root (x:=x) (r:=2) le_rfl e
  refine ⟨a,c,j,?_⟩
  change best d = material (([whole doubleRoot] ++ bs.map whole).length + 1) (.node cs) at w
  rw [List.length_append,List.length_map,show [whole doubleRoot].length + bs.length + 1 =
    2 + bs.length by simp;omega,l] at w
  have o := materials c (r:=2+bs.length) (by omega) f
  exact prefix_sandwich c (o.1.trans_eq w.symm) (w.trans_le o.2) h.1 (support_strong u t)
end R5ZBTZone
